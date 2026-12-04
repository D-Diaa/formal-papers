module

public import PaperLib.CategoryTheory.Triangulated.SerreFunctor
public import PaperLib.CategoryTheory.Triangulated.StrongGeneration

import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Homology.DerivedCategory.Perfect

/-!
# Calabi–Yau Orthogonal Decompositions and Adjoint Internal-Hom Intertwining

Orthogonal decompositions of pretriangulated categories, Calabi–Yau collapse of semiorthogonal
decompositions under shift duality or a Bondal–Kapranov Serre functor, a categorical
indecomposability criterion from non-vanishing shifted morphisms on direct summands, Yoneda
intertwining for adjoint pushforwards of internal-Hom objects, and concrete `[Nontrivial]`
witnesses (building on strong-generation theory in
`PaperLib.CategoryTheory.Triangulated.StrongGeneration`):

## Main declarations

- `ObjectProperty.IsOrthogonalPair`, `ObjectProperty.IsTrivialDecomposition`,
  `ObjectProperty.IsOrthogonalDecomposition`, `ObjectProperty.sodBiprodIso`,
  `ObjectProperty.IsOrthogonalDecomposition.symm`: orthogonal pairs, triviality, orthogonal
  decompositions, and biproduct splitting of decomposition triangles.
- `SerreFunctor.hom_eq_zero_iff_shift_of_isCalabiYau`,
  `ObjectProperty.isOrthogonalPair_of_shift_duality`,
  `ObjectProperty.isOrthogonalDecomposition_of_shift_duality`,
  `ObjectProperty.isOrthogonalPair_of_isCalabiYau`,
  `ObjectProperty.isOrthogonalDecomposition_of_isCalabiYau`,
  `ObjectProperty.isTrivialDecomposition_of_shift_duality`,
  `ObjectProperty.isTrivialDecomposition_of_isCalabiYau`: Calabi–Yau collapse and indecomposability
  transfer.
- `ObjectProperty.isTrivialDecomposition_of_orthogonal_family`,
  `ObjectProperty.isTrivialDecomposition_of_leftAdmissible_family`: indecomposability from
  non-vanishing shifted morphisms on retracts of a detecting family.
- `adjointPushforwardIsoOfHomEquiv`, `adjointPushforwardIsoOfEquiv`, `internalHomEquivIso`,
  `adjointPushforwardInternalHomIso`: Yoneda intertwining for adjoint pushforwards and internal
  Homs.
- `ObjectProperty.exists_nontrivial_isOrthogonalDecomposition_intHomotopy`,
  `ObjectProperty.isSemiorthogonalPair_and_not_isOrthogonalPair_derivedInt`,
  `ObjectProperty.isOrthogonalPair_evenOdd_gradedFGModuleCat_of_isCalabiYau`,
  `ObjectProperty.boundedDerivedFGModuleCatRat_shift_duality`,
  `ObjectProperty.isTrivialDecomposition_boundedDerivedFGModuleCatRat`: nontrivial witnesses.
-/

@[expose] public section

universe w u_k v v' v₁ v₂ v₃ u u' u₁ u₂ u₃

namespace CategoryTheory

open Category Limits Preadditive Pretriangulated ZeroObject

/-! ### 1. Orthogonal pairs, orthogonal decompositions, and triviality -/

namespace ObjectProperty

section OrthogonalPair

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- `(A, B)` is an **orthogonal pair** if every morphism between `A` and `B` in either direction
vanishes. -/
class IsOrthogonalPair (A B : ObjectProperty C) : Prop extends IsSemiorthogonalPair A B where
  /-- Every morphism from `A` to `B` also vanishes. -/
  toIsSemiorthogonalPair_symm : IsSemiorthogonalPair B A

/-- An orthogonal pair `(A, B)` is also a semiorthogonal pair in the reversed order `(B, A)`. -/
instance instIsSemiorthogonalPairSymmOfIsOrthogonalPair (A B : ObjectProperty C)
    [IsOrthogonalPair A B] : IsSemiorthogonalPair B A :=
  IsOrthogonalPair.toIsSemiorthogonalPair_symm

/-- Unfolding characterization of `IsOrthogonalPair`. -/
@[simp, grind =] theorem isOrthogonalPair_iff (A B : ObjectProperty C) :
    IsOrthogonalPair A B ↔ IsSemiorthogonalPair A B ∧ IsSemiorthogonalPair B A :=
  ⟨fun h ↦ ⟨h.toIsSemiorthogonalPair, h.toIsSemiorthogonalPair_symm⟩, fun ⟨_, hBA⟩ ↦ ⟨hBA⟩⟩

/-- Symmetry of `IsOrthogonalPair`. -/
theorem IsOrthogonalPair.symm {A B : ObjectProperty C} [IsOrthogonalPair A B] :
    IsOrthogonalPair B A := (isOrthogonalPair_iff B A).mpr ⟨inferInstance, inferInstance⟩

/-- Commutativity equivalence for `IsOrthogonalPair`. -/
theorem isOrthogonalPair_comm (A B : ObjectProperty C) :
    IsOrthogonalPair A B ↔ IsOrthogonalPair B A :=
  ⟨fun _ ↦ IsOrthogonalPair.symm, fun _ ↦ IsOrthogonalPair.symm⟩

/-- In an orthogonal pair `(A, B)`, every morphism from `A` to `B` vanishes. -/
theorem IsOrthogonalPair.eq_zero_left {A B : ObjectProperty C} [IsOrthogonalPair A B] {X Y : C}
    (hA : A X) (hB : B Y) (f : X ⟶ Y) : f = 0 :=
  IsSemiorthogonalPair.eq_zero (A := B) (B := A) hA hB f

/-- In an orthogonal pair `(A, B)`, every morphism from `B` to `A` vanishes. -/
theorem IsOrthogonalPair.eq_zero_right {A B : ObjectProperty C} [IsOrthogonalPair A B] {X Y : C}
    (hB : B X) (hA : A Y) (f : X ⟶ Y) : f = 0 :=
  IsSemiorthogonalPair.eq_zero (A := A) (B := B) hB hA f

/-- Antitone closure of `IsOrthogonalPair` in both arguments. -/
theorem IsOrthogonalPair.mono {A A' B B' : ObjectProperty C} [IsOrthogonalPair A B]
    (hA : A' ≤ A) (hB : B' ≤ B) : IsOrthogonalPair A' B' :=
  (isOrthogonalPair_iff A' B').mpr
    ⟨IsSemiorthogonalPair.mono hA hB, IsSemiorthogonalPair.mono hB hA⟩

/-- `(⊥, P)` is an orthogonal pair. -/
instance instIsOrthogonalPairBotLeft (P : ObjectProperty C) : IsOrthogonalPair ⊥ P :=
  (isOrthogonalPair_iff ⊥ P).mpr ⟨inferInstance, inferInstance⟩

/-- `(P, ⊥)` is an orthogonal pair. -/
instance instIsOrthogonalPairBotRight (P : ObjectProperty C) : IsOrthogonalPair P ⊥ :=
  (isOrthogonalPair_iff P ⊥).mpr ⟨inferInstance, inferInstance⟩

/-- Isomorphism closure preserves `IsOrthogonalPair`. -/
@[grind =] theorem isOrthogonalPair_isoClosure_iff (A B : ObjectProperty C) :
    IsOrthogonalPair A.isoClosure B.isoClosure ↔ IsOrthogonalPair A B := by
  simp only [isOrthogonalPair_iff, isSemiorthogonalPair_isoClosure_iff]

/-- Opposite duality for `IsOrthogonalPair`. -/
@[grind =] theorem isOrthogonalPair_op_iff (A B : ObjectProperty C) :
    IsOrthogonalPair A.op B.op ↔ IsOrthogonalPair A B := by
  simp only [isOrthogonalPair_iff, isSemiorthogonalPair_op_iff, and_comm]

end OrthogonalPair

section TrivialDecomposition

variable {C : Type u} [Category.{v} C]

/-- A pair `(A, B)` of object properties is a **trivial decomposition** if all objects of `A` are
zero or all objects of `B` are zero. -/
def IsTrivialDecomposition (A B : ObjectProperty C) : Prop :=
  (∀ X, A X → IsZero X) ∨ (∀ X, B X → IsZero X)

/-- Definitional unfolding of `IsTrivialDecomposition`. -/
theorem isTrivialDecomposition_def (A B : ObjectProperty C) :
    IsTrivialDecomposition A B = ((∀ X, A X → IsZero X) ∨ (∀ X, B X → IsZero X)) := rfl

/-- Unfolding characterization of `IsTrivialDecomposition`. -/
@[simp, grind =] theorem isTrivialDecomposition_iff (A B : ObjectProperty C) :
    IsTrivialDecomposition A B ↔ (∀ X, A X → IsZero X) ∨ (∀ X, B X → IsZero X) := Iff.rfl

/-- Symmetry of `IsTrivialDecomposition`. -/
theorem IsTrivialDecomposition.symm {A B : ObjectProperty C} (h : IsTrivialDecomposition A B) :
    IsTrivialDecomposition B A := Or.symm h

/-- Commutativity equivalence for `IsTrivialDecomposition`. -/
theorem isTrivialDecomposition_comm (A B : ObjectProperty C) :
    IsTrivialDecomposition A B ↔ IsTrivialDecomposition B A := Or.comm

/-- `(⊥, P)` is a trivial decomposition. -/
theorem isTrivialDecomposition_bot_left (P : ObjectProperty C) :
    IsTrivialDecomposition (⊥ : ObjectProperty C) P := Or.inl fun _ h ↦ False.elim h

/-- `(P, ⊥)` is a trivial decomposition. -/
theorem isTrivialDecomposition_bot_right (P : ObjectProperty C) :
    IsTrivialDecomposition P (⊥ : ObjectProperty C) := Or.inr fun _ h ↦ False.elim h

/-- `(IsZero, P)` is a trivial decomposition. -/
theorem isTrivialDecomposition_isZero_left (P : ObjectProperty C) :
    IsTrivialDecomposition (IsZero : ObjectProperty C) P := Or.inl fun _ h ↦ h

/-- `(P, IsZero)` is a trivial decomposition. -/
theorem isTrivialDecomposition_isZero_right (P : ObjectProperty C) :
    IsTrivialDecomposition P (IsZero : ObjectProperty C) := Or.inr fun _ h ↦ h

end TrivialDecomposition

section OrthogonalDecomposition

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `(A, B)` is an **orthogonal decomposition** of a pretriangulated category `C` if it is a
semiorthogonal decomposition and all morphisms from `A` to `B` also vanish. -/
class IsOrthogonalDecomposition (A B : ObjectProperty C) : Prop extends
    IsSemiorthogonalDecomposition A B, IsOrthogonalPair A B

/-- Unfolding characterization of `IsOrthogonalDecomposition`. -/
@[simp, grind =] theorem isOrthogonalDecomposition_iff (A B : ObjectProperty C) :
    IsOrthogonalDecomposition A B ↔ IsSemiorthogonalDecomposition A B ∧ IsSemiorthogonalPair B A :=
  ⟨fun h ↦ ⟨h.toIsSemiorthogonalDecomposition, h.toIsSemiorthogonalPair_symm⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsOrthogonalDecomposition.mk _ _ _ _ _ _ _ A B h₁ h₂⟩

/-- In an orthogonal decomposition `(A, B)` with shift-stable `B`, the connecting morphism
`sodConnMor A B X : A_X ⟶ B_X⟦1⟧` vanishes for every `X : C`. -/
@[simp, grind =] theorem sodConnMor_eq_zero_of_isOrthogonalDecomposition (A B : ObjectProperty C)
    [IsStableUnderShift B ℤ] [IsOrthogonalDecomposition A B] (X : C) : sodConnMor A B X = 0 :=
  IsOrthogonalPair.eq_zero_left (A := A) (B := B)
    (sodLeftObj_prop A B X) (B.le_shift (1 : ℤ) _ (sodRightObj_prop A B X)) (sodConnMor A B X)

/-- **Biproduct splitting of orthogonal decomposition triangles**: every `X : C` splits as
`X ≅ sodRightObj A B X ⊞ sodLeftObj A B X` compatibly with `sodCounitMor` and `sodUnitMor`. -/
theorem exists_iso_biprod_of_isOrthogonalDecomposition (A B : ObjectProperty C)
    [IsStableUnderShift B ℤ] [IsOrthogonalDecomposition A B] (X : C) :
    ∃ e : X ≅ sodRightObj A B X ⊞ sodLeftObj A B X,
      sodCounitMor A B X ≫ e.hom = biprod.inl ∧ sodUnitMor A B X = e.hom ≫ biprod.snd :=
  exists_iso_binaryBiproduct_of_distTriang (sodTriangle A B X) (sodTriangle_distinguished A B X)
    (sodConnMor_eq_zero_of_isOrthogonalDecomposition A B X)

/-- Chosen splitting isomorphism `X ≅ sodRightObj A B X ⊞ sodLeftObj A B X`. -/
noncomputable def sodBiprodIso (A B : ObjectProperty C) [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] (X : C) : X ≅ sodRightObj A B X ⊞ sodLeftObj A B X :=
  (exists_iso_biprod_of_isOrthogonalDecomposition A B X).choose

/-- Definitional unfolding of `sodBiprodIso`. -/
theorem sodBiprodIso_def (A B : ObjectProperty C) [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] (X : C) :
    sodBiprodIso A B X = (exists_iso_biprod_of_isOrthogonalDecomposition A B X).choose := rfl

/-- Compatibility of `sodBiprodIso` with the counit morphism `sodCounitMor`. -/
@[simp, grind =] theorem sodCounitMor_comp_sodBiprodIso_hom (A B : ObjectProperty C)
    [IsStableUnderShift B ℤ] [IsOrthogonalDecomposition A B] (X : C) :
    sodCounitMor A B X ≫ (sodBiprodIso A B X).hom = biprod.inl :=
  (exists_iso_biprod_of_isOrthogonalDecomposition A B X).choose_spec.1

/-- Compatibility of `sodBiprodIso` with the unit morphism `sodUnitMor`. -/
@[simp, grind =] theorem sodBiprodIso_hom_comp_snd (A B : ObjectProperty C)
    [IsStableUnderShift B ℤ] [IsOrthogonalDecomposition A B] (X : C) :
    (sodBiprodIso A B X).hom ≫ biprod.snd = sodUnitMor A B X :=
  (exists_iso_biprod_of_isOrthogonalDecomposition A B X).choose_spec.2.symm

/-- The right component `sodRightObj A B X` is a retract of `X` in an orthogonal decomposition. -/
noncomputable def sodRightObjRetract (A B : ObjectProperty C) [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] (X : C) : Retract (sodRightObj A B X) X :=
  (BinaryBiproduct.bicone (sodRightObj A B X) (sodLeftObj A B X)).retract_left.trans
    (sodBiprodIso A B X).symm.retract

/-- Definitional unfolding of `sodRightObjRetract`. -/
theorem sodRightObjRetract_def (A B : ObjectProperty C) [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] (X : C) :
    sodRightObjRetract A B X =
      (BinaryBiproduct.bicone (sodRightObj A B X) (sodLeftObj A B X)).retract_left.trans
        (sodBiprodIso A B X).symm.retract := rfl

/-- The left component `sodLeftObj A B X` is a retract of `X` in an orthogonal decomposition. -/
noncomputable def sodLeftObjRetract (A B : ObjectProperty C) [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] (X : C) : Retract (sodLeftObj A B X) X :=
  (BinaryBiproduct.bicone (sodRightObj A B X) (sodLeftObj A B X)).retract_right.trans
    (sodBiprodIso A B X).symm.retract

/-- Definitional unfolding of `sodLeftObjRetract`. -/
theorem sodLeftObjRetract_def (A B : ObjectProperty C) [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] (X : C) :
    sodLeftObjRetract A B X =
      (BinaryBiproduct.bicone (sodRightObj A B X) (sodLeftObj A B X)).retract_right.trans
        (sodBiprodIso A B X).symm.retract := rfl

/-- Symmetry of `IsOrthogonalDecomposition` when `B` is shift-stable. -/
theorem IsOrthogonalDecomposition.symm {A B : ObjectProperty C} [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] : IsOrthogonalDecomposition B A := by
  rw [isOrthogonalDecomposition_iff]
  refine ⟨⟨fun X ↦ ?_⟩, inferInstance⟩
  let e : sodLeftObj A B X ⊞ sodRightObj A B X ≅ X :=
    biprod.braiding (sodLeftObj A B X) (sodRightObj A B X) ≪≫ (sodBiprodIso A B X).symm
  let T : Triangle C := Triangle.mk (biprod.inl ≫ e.hom) (e.inv ≫ biprod.snd) 0
  have hIso : binaryBiproductTriangle (sodLeftObj A B X) (sodRightObj A B X) ≅ T :=
    Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _)
      (by simp [T, binaryBiproductTriangle]) (by simp [T, binaryBiproductTriangle])
      (by simp [T, binaryBiproductTriangle])
  exact ⟨sodLeftObj A B X, sodRightObj A B X, T.mor₁, T.mor₂, T.mor₃,
    sodLeftObj_prop A B X, sodRightObj_prop A B X,
    isomorphic_distinguished _ (binaryBiproductTriangle_distinguished _ _) _ hIso.symm⟩

/-- In a shift-stable orthogonal decomposition `(A, B)` with isomorphism-closed `B`, the left and
right orthogonals of `A` coincide. -/
theorem leftOrthogonal_eq_rightOrthogonal_of_isOrthogonalDecomposition (A B : ObjectProperty C)
    [IsClosedUnderIsomorphisms B] [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ]
    [IsOrthogonalDecomposition A B] :
    A.leftOrthogonal = A.rightOrthogonal := by
  have _ : IsOrthogonalDecomposition B A := IsOrthogonalDecomposition.symm
  rw [← eq_leftOrthogonal_of_isSemiorthogonalDecomposition A B,
    ← eq_rightOrthogonal_of_isSemiorthogonalDecomposition B A]

/-- On `C' × D'`, the product kernel decomposition `⟨C' × {0}, {0} × D'⟩` is orthogonal. -/
instance instIsOrthogonalDecompositionProdKernel (C' D' : Type*) [Category* C'] [Preadditive C']
    [HasZeroObject C'] [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
    [Category* D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] :
    IsOrthogonalDecomposition (CategoryTheory.Prod.snd C' D').kernel
      (CategoryTheory.Prod.fst C' D').kernel :=
  (isOrthogonalDecomposition_iff _ _).mpr ⟨inferInstance, inferInstance⟩

end OrthogonalDecomposition

end ObjectProperty

/-! ### 2. Calabi–Yau semiorthogonal-to-orthogonal collapse -/

section CalabiYauCollapse

namespace SerreFunctor

/-- **Calabi–Yau shift-vanishing duality**: over a field `k`, if a Serre functor `S` is
`d`-Calabi–Yau, then all morphisms `X ⟶ Y` vanish iff all morphisms `Y ⟶ X⟦d⟧` vanish. -/
theorem hom_eq_zero_iff_shift_of_isCalabiYau {k : Type u_k} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasShift C ℤ] (S : SerreFunctor k C) (d : ℤ)
    [S.IsCalabiYau d] (X Y : C) : (∀ f : X ⟶ Y, f = 0) ↔ ∀ g : Y ⟶ X⟦d⟧, g = 0 := by
  obtain ⟨cy⟩ := IsCalabiYau.nonempty_structure (S := S) (d := d)
  rw [S.hom_eq_zero_iff X Y]
  let e : S.functor.obj X ≅ X⟦d⟧ := cy.iso.app X
  exact ⟨fun h g ↦ by simpa [Category.assoc] using congrArg (· ≫ e.hom) (h (g ≫ e.inv)),
    fun h g ↦ by simpa [Category.assoc] using congrArg (· ≫ e.inv) (h (g ≫ e.hom))⟩

end SerreFunctor

namespace ObjectProperty

/-- **Abstract Calabi–Yau pair collapse** under `d`-shift vanishing duality. -/
theorem isOrthogonalPair_of_shift_duality {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasShift C ℤ] (A B : ObjectProperty C) [IsStableUnderShift A ℤ] [IsSemiorthogonalPair A B]
    (d : ℤ) (hSerre : ∀ ⦃X Y : C⦄, (∀ f : X ⟶ Y, f = 0) ↔ ∀ g : Y ⟶ X⟦d⟧, g = 0) :
    IsOrthogonalPair A B :=
  (isOrthogonalPair_iff A B).mpr ⟨inferInstance, ⟨fun _ _ hA hB f ↦
    (hSerre.mpr fun g ↦
      IsSemiorthogonalPair.eq_zero (A := A) (B := B) hB (A.le_shift d _ hA) g) f⟩⟩

/-- **Bondal–Kapranov Calabi–Yau pair collapse** under a `d`-Calabi–Yau Serre functor. -/
theorem isOrthogonalPair_of_isCalabiYau {k : Type u_k} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasShift C ℤ] (S : SerreFunctor k C) (d : ℤ) [S.IsCalabiYau d]
    (A B : ObjectProperty C) [IsStableUnderShift A ℤ] [IsSemiorthogonalPair A B] :
    IsOrthogonalPair A B :=
  isOrthogonalPair_of_shift_duality A B d fun _ _ ↦ S.hom_eq_zero_iff_shift_of_isCalabiYau d _ _

section PretriangulatedCollapse

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Abstract Calabi–Yau decomposition collapse** under `d`-shift vanishing duality. -/
theorem isOrthogonalDecomposition_of_shift_duality (A B : ObjectProperty C)
    [IsStableUnderShift A ℤ] [IsSemiorthogonalDecomposition A B] (d : ℤ)
    (hSerre : ∀ ⦃X Y : C⦄, (∀ f : X ⟶ Y, f = 0) ↔ ∀ g : Y ⟶ X⟦d⟧, g = 0) :
    IsOrthogonalDecomposition A B := by
  have _ : IsOrthogonalPair A B := isOrthogonalPair_of_shift_duality A B d hSerre
  exact (isOrthogonalDecomposition_iff A B).mpr ⟨inferInstance, inferInstance⟩

/-- **Bondal–Kapranov Calabi–Yau decomposition collapse** under a `d`-Calabi–Yau Serre functor. -/
theorem isOrthogonalDecomposition_of_isCalabiYau {k : Type u_k} [Field k] [Linear k C]
    (S : SerreFunctor k C) (d : ℤ) [S.IsCalabiYau d] (A B : ObjectProperty C)
    [IsStableUnderShift A ℤ] [IsSemiorthogonalDecomposition A B] : IsOrthogonalDecomposition A B :=
  isOrthogonalDecomposition_of_shift_duality A B d fun _ _ ↦
    S.hom_eq_zero_iff_shift_of_isCalabiYau d _ _

/-- **Indecomposability transfer under abstract Calabi–Yau shift duality**. -/
theorem isTrivialDecomposition_of_shift_duality (d : ℤ)
    (hSerre : ∀ ⦃X Y : C⦄, (∀ f : X ⟶ Y, f = 0) ↔ ∀ g : Y ⟶ X⟦d⟧, g = 0)
    (hIndec : ∀ (A B : ObjectProperty C) [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ]
      [IsOrthogonalDecomposition A B], IsTrivialDecomposition A B)
    (A B : ObjectProperty C) [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ]
    [IsSemiorthogonalDecomposition A B] : IsTrivialDecomposition A B := by
  have _ : IsOrthogonalDecomposition A B := isOrthogonalDecomposition_of_shift_duality A B d hSerre
  exact hIndec A B

/-- **Indecomposability transfer under a `d`-Calabi–Yau Serre functor**. -/
theorem isTrivialDecomposition_of_isCalabiYau {k : Type u_k} [Field k] [Linear k C]
    (S : SerreFunctor k C) (d : ℤ) [S.IsCalabiYau d]
    (hIndec : ∀ (A B : ObjectProperty C) [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ]
      [IsOrthogonalDecomposition A B], IsTrivialDecomposition A B)
    (A B : ObjectProperty C) [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ]
    [IsSemiorthogonalDecomposition A B] : IsTrivialDecomposition A B :=
  isTrivialDecomposition_of_shift_duality d
    (fun _ _ ↦ S.hom_eq_zero_iff_shift_of_isCalabiYau d _ _) hIndec A B

end PretriangulatedCollapse

end ObjectProperty

end CalabiYauCollapse

/-! ### 3. Indecomposability criterion from non-vanishing shifted Homs on summands -/

namespace ObjectProperty

/-- For a shift-stable left-admissible subcategory `P ⊆ D`, existence of a nonzero morphism
`P.ι.leftAdjoint.obj V ⟶ Z⟦n⟧` is equivalent to existence of a nonzero morphism `V ⟶ Z.obj⟦n⟧`. -/
theorem exists_ne_zero_hom_leftAdjoint_shift_iff {D : Type u} [Category.{v} D] [HasShift D ℤ]
    [Preadditive D] (P : ObjectProperty D) [IsStableUnderShift P ℤ] [P.IsLeftAdmissible] (V : D)
    (Z : P.FullSubcategory) (n : ℤ) :
    (∃ f : P.ι.leftAdjoint.obj V ⟶ Z⟦n⟧, f ≠ 0) ↔ ∃ g : V ⟶ Z.obj⟦n⟧, g ≠ 0 := by
  let adj := Adjunction.ofIsRightAdjoint P.ι
  let e : P.ι.obj (Z⟦n⟧) ≅ Z.obj⟦n⟧ := (P.ι.commShiftIso n).app Z
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨adj.homEquiv V (Z⟦n⟧) f ≫ e.hom, fun h0 ↦ hf ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨(adj.homEquiv V (Z⟦n⟧)).symm (g ≫ e.inv), fun h0 ↦ hg ?_⟩⟩
  · have h1 : adj.homEquiv V (Z⟦n⟧) f = 0 := by
      simpa [Category.assoc] using congrArg (· ≫ e.inv) h0
    exact (adj.homEquiv V (Z⟦n⟧)).injective (by rw [h1, adj.homEquiv_unit, P.ι.map_zero, comp_zero])
  · have h1 : g ≫ e.inv = 0 := by
      have h2 := congrArg (adj.homEquiv V (Z⟦n⟧)) h0
      rwa [Equiv.apply_symm_apply, adj.homEquiv_unit, P.ι.map_zero, comp_zero] at h2
    simpa [Category.assoc] using congrArg (· ≫ e.hom) h1

section IndecomposabilityCriterion

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private lemma eq_zero_of_biprod_iso_components {X X₁ X₂ Z : D} (e : X ≅ X₁ ⊞ X₂) (f : X ⟶ Z)
    (h₁ : biprod.inl ≫ e.inv ≫ f = 0) (h₂ : biprod.inr ≫ e.inv ≫ f = 0) : f = 0 := by
  have hinv : e.inv ≫ f = 0 := by
    calc e.inv ≫ f
      _ = (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ (e.inv ≫ f) := by
            rw [biprod.total, id_comp]
      _ = biprod.fst ≫ (biprod.inl ≫ e.inv ≫ f) + biprod.snd ≫ (biprod.inr ≫ e.inv ≫ f) := by
            simp only [add_comp, assoc]
      _ = 0 := by rw [h₁, h₂, comp_zero, comp_zero, add_zero]
  simpa only [assoc, Iso.hom_inv_id_assoc, comp_zero] using congrArg (e.hom ≫ ·) hinv

/-- **Indecomposability criterion from non-vanishing shifted Homs on direct summands**: if `(A, B)`
is a shift-stable orthogonal decomposition of `D`, and `G : ι → D` detects all nonzero objects
while every pair of nonzero retracts of `G i` and `G j` admits a nonzero shifted morphism, then
`(A, B)` is trivial. -/
theorem isTrivialDecomposition_of_orthogonal_family {ι : Sort*} (A B : ObjectProperty D)
    [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ] [IsOrthogonalDecomposition A B]
    (G : ι → D)
    (hHom : ∀ (i j : ι) {X Y : D}, ¬ IsZero X → ¬ IsZero Y →
      Retract X (G i) → Retract Y (G j) → ∃ (n : ℤ) (f : X ⟶ Y⟦n⟧), f ≠ 0)
    (hDet : ∀ Z : D, ¬ IsZero Z → ∃ (i : ι) (n : ℤ) (f : G i ⟶ Z⟦n⟧), f ≠ 0) :
    IsTrivialDecomposition A B := by
  by_contra htriv
  rw [isTrivialDecomposition_iff, not_or] at htriv; push Not at htriv
  obtain ⟨⟨ZA, hAZA, hZA⟩, ⟨ZB, hBZB, hZB⟩⟩ := htriv
  obtain ⟨i, n₁, f₁, hf₁⟩ := hDet ZA hZA
  obtain ⟨j, n₂, f₂, hf₂⟩ := hDet ZB hZB
  have hXA : ¬ IsZero (sodLeftObj A B (G i)) := fun h0 ↦ hf₁ <|
    eq_zero_of_biprod_iso_components (sodBiprodIso A B (G i)) f₁
      (IsOrthogonalPair.eq_zero_right (A := A) (B := B)
        (sodRightObj_prop A B (G i)) (A.le_shift n₁ ZA hAZA) _) (h0.eq_of_src _ 0)
  have hYB : ¬ IsZero (sodRightObj A B (G j)) := fun h0 ↦ hf₂ <|
    eq_zero_of_biprod_iso_components (sodBiprodIso A B (G j)) f₂ (h0.eq_of_src _ 0)
      (IsOrthogonalPair.eq_zero_left (A := A) (B := B)
        (sodLeftObj_prop A B (G j)) (B.le_shift n₂ ZB hBZB) _)
  obtain ⟨n, h, hh⟩ := hHom i j hXA hYB
    (sodLeftObjRetract A B (G i)) (sodRightObjRetract A B (G j))
  exact hh (IsOrthogonalPair.eq_zero_left (A := A) (B := B)
    (sodLeftObj_prop A B (G i)) (B.le_shift n _ (sodRightObj_prop A B (G j))) h)

/-- **Left-admissible subcategory specialization of the indecomposability criterion**. -/
theorem isTrivialDecomposition_of_leftAdmissible_family {ι : Sort*} (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsLeftAdmissible] (A B : ObjectProperty P.FullSubcategory)
    [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ] [IsOrthogonalDecomposition A B]
    (V : ι → D)
    (hHom : ∀ (i j : ι) {X Y : P.FullSubcategory}, ¬ IsZero X → ¬ IsZero Y →
      Retract X (P.ι.leftAdjoint.obj (V i)) → Retract Y (P.ι.leftAdjoint.obj (V j)) →
      ∃ (n : ℤ) (f : X ⟶ Y⟦n⟧), f ≠ 0)
    (hDet : ∀ Z : P.FullSubcategory, ¬ IsZero Z →
      ∃ (i : ι) (n : ℤ) (f : V i ⟶ Z.obj⟦n⟧), f ≠ 0) :
    IsTrivialDecomposition A B :=
  isTrivialDecomposition_of_orthogonal_family A B (fun i ↦ P.ι.leftAdjoint.obj (V i)) hHom
    fun Z hZ ↦ by
      obtain ⟨i, n, f, hf⟩ := hDet Z hZ
      obtain ⟨f', hf'⟩ := (exists_ne_zero_hom_leftAdjoint_shift_iff P (V i) Z n).mpr ⟨f, hf⟩
      exact ⟨i, n, f', hf'⟩

end IndecomposabilityCriterion

end ObjectProperty

/-! ### 4. Adjoint internal-Hom intertwining via Yoneda -/

section AdjointInternalHom

variable {B : Type u₁} [Category.{v₁} B] {A : Type u₂} [Category.{v₂} A]
  {E : Type u₃} [Category.{v₃} E]

section HomEquivIntertwining

variable {jStar : B ⥤ A} {jPush : A ⥤ B} (hJ : jStar ⊣ jPush)
  {etaStar : B ⥤ E} {etaPush : E ⥤ B} (hEta : etaStar ⊣ etaPush) {iHomA : A} {iHomE : E}
  (ψ : ∀ X : B, (jStar.obj X ⟶ iHomA) ≃ (etaStar.obj X ⟶ iHomE))
  (hψ : ∀ ⦃X' X : B⦄ (f : X' ⟶ X) (g : jStar.obj X ⟶ iHomA),
    ψ X' (jStar.map f ≫ g) = etaStar.map f ≫ ψ X g)

include hψ in
private lemma equiv_symm_naturality {X' X : B} (f : X' ⟶ X) (g : etaStar.obj X ⟶ iHomE) :
    (ψ X').symm (etaStar.map f ≫ g) = jStar.map f ≫ (ψ X).symm g :=
  (ψ X').injective (by rw [Equiv.apply_symm_apply, hψ, Equiv.apply_symm_apply])

/-- **Yoneda intertwining isomorphism for adjoint pushforwards**: given `hJ : jStar ⊣ jPush`,
`hEta : etaStar ⊣ etaPush`, and natural bijections
`ψ X : (jStar.obj X ⟶ iHomA) ≃ (etaStar.obj X ⟶ iHomE)`, yields
`jPush.obj iHomA ≅ etaPush.obj iHomE`. -/
noncomputable def adjointPushforwardIsoOfHomEquiv : jPush.obj iHomA ≅ etaPush.obj iHomE where
  hom := hEta.homEquiv (jPush.obj iHomA) iHomE (ψ (jPush.obj iHomA) (hJ.counit.app iHomA))
  inv := hJ.homEquiv (etaPush.obj iHomE) iHomA
    ((ψ (etaPush.obj iHomE)).symm (hEta.counit.app iHomE))
  hom_inv_id := by
    rw [← hJ.homEquiv_naturality_left, ← equiv_symm_naturality ψ hψ, ← hEta.homEquiv_counit,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, hJ.homEquiv_unit,
      hJ.right_triangle_components]
  inv_hom_id := by
    rw [← hEta.homEquiv_naturality_left, ← hψ, ← hJ.homEquiv_counit,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply, hEta.homEquiv_unit,
      hEta.right_triangle_components]

/-- Definitional formula for `(adjointPushforwardIsoOfHomEquiv hJ hEta ψ hψ).hom`. -/
theorem adjointPushforwardIsoOfHomEquiv_hom_def :
    (adjointPushforwardIsoOfHomEquiv hJ hEta ψ hψ).hom =
      hEta.homEquiv (jPush.obj iHomA) iHomE (ψ (jPush.obj iHomA) (hJ.counit.app iHomA)) := rfl

/-- Definitional formula for `(adjointPushforwardIsoOfHomEquiv hJ hEta ψ hψ).inv`. -/
theorem adjointPushforwardIsoOfHomEquiv_inv_def :
    (adjointPushforwardIsoOfHomEquiv hJ hEta ψ hψ).inv =
      hJ.homEquiv (etaPush.obj iHomE) iHomA
        ((ψ (etaPush.obj iHomE)).symm (hEta.counit.app iHomE)) := rfl

/-- Yoneda evaluation formula for postcomposition with `(adjointPushforwardIsoOfHomEquiv ...).hom`.
-/
@[simp, grind =] theorem comp_adjointPushforwardIsoOfHomEquiv_hom {X : B}
    (g : X ⟶ jPush.obj iHomA) :
    g ≫ (adjointPushforwardIsoOfHomEquiv hJ hEta ψ hψ).hom =
      hEta.homEquiv X iHomE (ψ X ((hJ.homEquiv X iHomA).symm g)) := by
  rw [adjointPushforwardIsoOfHomEquiv_hom_def, ← hEta.homEquiv_naturality_left, ← hψ,
    ← hJ.homEquiv_counit]

/-- Yoneda evaluation formula for postcomposition with `(adjointPushforwardIsoOfHomEquiv ...).inv`.
-/
@[simp, grind =] theorem comp_adjointPushforwardIsoOfHomEquiv_inv {X : B}
    (g : X ⟶ etaPush.obj iHomE) :
    g ≫ (adjointPushforwardIsoOfHomEquiv hJ hEta ψ hψ).inv =
      hJ.homEquiv X iHomA ((ψ X).symm ((hEta.homEquiv X iHomE).symm g)) := by
  rw [adjointPushforwardIsoOfHomEquiv_inv_def, ← hJ.homEquiv_naturality_left,
    ← equiv_symm_naturality ψ hψ, ← hEta.homEquiv_counit]

end HomEquivIntertwining

section EquivIntertwining

variable {jStar : B ⥤ A} {jPush : A ⥤ B} (hJ : jStar ⊣ jPush)
  {etaStar : B ⥤ E} {etaPush : E ⥤ B} (hEta : etaStar ⊣ etaPush)
  (e : A ≌ E) (α : jStar ⋙ e.functor ≅ etaStar) {iHomA : A} {iHomE : E}
  (β : e.functor.obj iHomA ≅ iHomE)

/-- **Adjoint pushforward intertwining along an equivalence**: given `hJ : jStar ⊣ jPush`,
`hEta : etaStar ⊣ etaPush`, `e : A ≌ E`, `α : jStar ⋙ e.functor ≅ etaStar`, and
`β : e.functor.obj iHomA ≅ iHomE`, yields `jPush.obj iHomA ≅ etaPush.obj iHomE`. -/
noncomputable def adjointPushforwardIsoOfEquiv : jPush.obj iHomA ≅ etaPush.obj iHomE :=
  adjointPushforwardIsoOfHomEquiv hJ hEta
    (fun X ↦ e.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (α.app X) β))
    (fun {X' X} f g ↦ by
      simp only [Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
        Iso.app_inv, Functor.map_comp, assoc]
      have hnat := congrArg (· ≫ e.functor.map g ≫ β.hom) (α.inv.naturality f)
      simpa only [Functor.comp_map, assoc] using hnat.symm)

/-- Unfolding identity for `(adjointPushforwardIsoOfEquiv hJ hEta e α β).hom`. -/
theorem adjointPushforwardIsoOfEquiv_hom_def :
    (adjointPushforwardIsoOfEquiv hJ hEta e α β).hom =
      hEta.homEquiv (jPush.obj iHomA) iHomE
        (α.inv.app (jPush.obj iHomA) ≫ e.functor.map (hJ.counit.app iHomA) ≫ β.hom) := by
  simp [adjointPushforwardIsoOfEquiv, adjointPushforwardIsoOfHomEquiv_hom_def]

/-- Yoneda evaluation formula for `adjointPushforwardIsoOfEquiv`. -/
@[simp, grind =] theorem comp_adjointPushforwardIsoOfEquiv_hom {X : B} (g : X ⟶ jPush.obj iHomA) :
    g ≫ (adjointPushforwardIsoOfEquiv hJ hEta e α β).hom =
      hEta.homEquiv X iHomE
        (α.inv.app X ≫ e.functor.map ((hJ.homEquiv X iHomA).symm g) ≫ β.hom) := by
  simp [adjointPushforwardIsoOfEquiv]

end EquivIntertwining

section InternalHomEquiv

variable (e : A ≌ E) {T_A : A ⥤ A} {T_E : E ⥤ E}
  (hT : T_A ⋙ e.functor ≅ e.functor ⋙ T_E) {G_A : A} {G_E : E} (hG : e.functor.obj G_A ≅ G_E)
  {iHomA : A} {iHomE : E}
  (adjA : ∀ Y : A, (Y ⟶ iHomA) ≃ (T_A.obj Y ⟶ G_A))
  (hadjA : ∀ ⦃Y' Y : A⦄ (f : Y' ⟶ Y) (g : Y ⟶ iHomA), adjA Y' (f ≫ g) = T_A.map f ≫ adjA Y g)
  (adjE : ∀ Z : E, (Z ⟶ iHomE) ≃ (T_E.obj Z ⟶ G_E))
  (hadjE : ∀ ⦃Z' Z : E⦄ (f : Z' ⟶ Z) (g : Z ⟶ iHomE), adjE Z' (f ≫ g) = T_E.map f ≫ adjE Z g)

/-- **Internal-Hom preservation under an equivalence**: if `e : A ≌ E` intertwines `T_A` and `T_E`
via `hT` and `G_A` with `G_E` via `hG`, and `iHomA`, `iHomE` represent `(T_A.obj - ⟶ G_A)` and
`(T_E.obj - ⟶ G_E)`, yields `e.functor.obj iHomA ≅ iHomE`. -/
noncomputable def internalHomEquivIso : e.functor.obj iHomA ≅ iHomE := by
  let ψ : ∀ Z : E, (e.inverse.obj Z ⟶ iHomA) ≃ (Z ⟶ iHomE) := fun Z ↦
    ((adjA (e.inverse.obj Z)).trans
      (e.fullyFaithfulFunctor.homEquiv.trans
        (Iso.homCongr ((hT.app (e.inverse.obj Z)) ≪≫ T_E.mapIso (e.counitIso.app Z)) hG))).trans
      (adjE Z).symm
  have hψ : ∀ ⦃Z' Z : E⦄ (f : Z' ⟶ Z) (g : e.inverse.obj Z ⟶ iHomA),
      ψ Z' (e.inverse.map f ≫ g) = f ≫ ψ Z g := fun {Z' Z} f g ↦ (adjE Z').injective <| by
    simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply, hadjE,
      Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply, Iso.trans_inv,
      Functor.mapIso_inv, Iso.app_inv, hadjA, Functor.map_comp, assoc]
    have h1 : T_E.map f ≫ T_E.map (e.counitIso.inv.app Z) =
        T_E.map (e.counitIso.inv.app Z') ≫ T_E.map (e.functor.map (e.inverse.map f)) := by
      rw [← T_E.map_comp, ← T_E.map_comp]; exact congrArg T_E.map (by simp)
    have h2 : T_E.map (e.functor.map (e.inverse.map f)) ≫ hT.inv.app (e.inverse.obj Z) =
        hT.inv.app (e.inverse.obj Z') ≫ e.functor.map (T_A.map (e.inverse.map f)) :=
      hT.inv.naturality (e.inverse.map f)
    calc T_E.map (e.counitIso.inv.app Z') ≫ hT.inv.app (e.inverse.obj Z') ≫
          e.functor.map (T_A.map (e.inverse.map f)) ≫
          e.functor.map (adjA (e.inverse.obj Z) g) ≫ hG.hom
      _ = T_E.map (e.counitIso.inv.app Z') ≫
            (T_E.map (e.functor.map (e.inverse.map f)) ≫ hT.inv.app (e.inverse.obj Z)) ≫
            e.functor.map (adjA (e.inverse.obj Z) g) ≫ hG.hom := by rw [h2]; simp only [assoc]
      _ = (T_E.map f ≫ T_E.map (e.counitIso.inv.app Z)) ≫ hT.inv.app (e.inverse.obj Z) ≫
            e.functor.map (adjA (e.inverse.obj Z) g) ≫ hG.hom := by rw [h1]; simp only [assoc]
      _ = _ := by simp only [assoc]
  exact adjointPushforwardIsoOfHomEquiv e.symm.toAdjunction Adjunction.id ψ hψ

/-- Yoneda evaluation formula for `(internalHomEquivIso e hT hG adjA hadjA adjE hadjE).hom`. -/
@[grind =] theorem comp_internalHomEquivIso_hom {Z : E} (g : Z ⟶ e.functor.obj iHomA) :
    adjE Z (g ≫ (internalHomEquivIso e hT hG adjA hadjA adjE hadjE).hom) =
      T_E.map (e.counitIso.inv.app Z) ≫ hT.inv.app (e.inverse.obj Z) ≫
        e.functor.map (adjA (e.inverse.obj Z)
          ((e.symm.toAdjunction.homEquiv Z iHomA).symm g)) ≫ hG.hom := by
  simp only [internalHomEquivIso, comp_adjointPushforwardIsoOfHomEquiv_hom,
    Adjunction.homEquiv_unit, Adjunction.id_unit, NatTrans.id_app, Functor.id_map]
  simp only [Functor.id_obj, id_comp, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, assoc,
    Equiv.apply_symm_apply]

/-- **Adjoint internal-Hom intertwining theorem**: combining `adjointPushforwardIsoOfEquiv` and
`internalHomEquivIso`, produces a canonical isomorphism `jPush.obj iHomA ≅ etaPush.obj iHomE`. -/
noncomputable def adjointPushforwardInternalHomIso
    {jStar : B ⥤ A} {jPush : A ⥤ B} (hJ : jStar ⊣ jPush)
    {etaStar : B ⥤ E} {etaPush : E ⥤ B} (hEta : etaStar ⊣ etaPush)
    (α : jStar ⋙ e.functor ≅ etaStar) : jPush.obj iHomA ≅ etaPush.obj iHomE :=
  adjointPushforwardIsoOfEquiv hJ hEta e α (internalHomEquivIso e hT hG adjA hadjA adjE hadjE)

/-- Unfolding identity for `adjointPushforwardInternalHomIso`. -/
theorem adjointPushforwardInternalHomIso_def
    {jStar : B ⥤ A} {jPush : A ⥤ B} (hJ : jStar ⊣ jPush)
    {etaStar : B ⥤ E} {etaPush : E ⥤ B} (hEta : etaStar ⊣ etaPush)
    (α : jStar ⋙ e.functor ≅ etaStar) :
    adjointPushforwardInternalHomIso e hT hG adjA hadjA adjE hadjE hJ hEta α =
      adjointPushforwardIsoOfEquiv hJ hEta e α
        (internalHomEquivIso e hT hG adjA hadjA adjE hadjE) := rfl

end InternalHomEquiv

end AdjointInternalHom

/-! ### 5. Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section ConcreteWitnesses

namespace ObjectProperty

/-- **Positive `[Nontrivial]` witness for `IsOrthogonalDecomposition`**: on `H × H`
(`H = HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)`), the kernel factors form a
nontrivial orthogonal decomposition. -/
theorem exists_nontrivial_isOrthogonalDecomposition_intHomotopy :
    let H := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
    IsOrthogonalDecomposition (CategoryTheory.Prod.snd H H).kernel
      (CategoryTheory.Prod.fst H H).kernel ∧
      ¬ IsTrivialDecomposition (CategoryTheory.Prod.snd H H).kernel
        (CategoryTheory.Prod.fst H H).kernel := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨_, _, ⟨X, hX, hX0⟩, ⟨Y, hY, hY0⟩⟩ := exists_nonZero_mem_prodKernel_intHomotopy
  rcases h with hA | hB
  · exact hX0 (hA X hX)
  · exact hY0 (hB Y hY)

/-- **Separating `[Nontrivial]` witness (`IsSemiorthogonalPair` vs `IsOrthogonalPair`)**: in
`DerivedCategory (ModuleCat.{0} ℤ)`, `(singleton ℤ[0], singleton (ZMod 2)[0])` is semiorthogonal
but not orthogonal. -/
theorem isSemiorthogonalPair_and_not_isOrthogonalPair_derivedInt
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    let S := DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0
    let A := ObjectProperty.singleton (S.obj (ModuleCat.of ℤ ℤ))
    let B := ObjectProperty.singleton (S.obj (ModuleCat.of ℤ (ZMod 2)))
    IsSemiorthogonalPair A B ∧ ¬ IsOrthogonalPair A B := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0
  let Z0 := S.obj (ModuleCat.of ℤ ℤ); let Z2 := S.obj (ModuleCat.of ℤ (ZMod 2))
  refine ⟨⟨fun X Y hB hA f ↦ ?_⟩, fun hO ↦ ?_⟩
  · obtain rfl := (ObjectProperty.singleton_iff Z2 X).mp hB
    obtain rfl := (ObjectProperty.singleton_iff Z0 Y).mp hA
    obtain ⟨g, rfl⟩ := S.map_surjective f
    have hg : g = 0 := by
      ext x
      have h2 : (2 : ℤ) • g.hom x = 0 := by
        rw [← map_zsmul, show (2 : ℤ) • x = 0 by fin_cases x <;> decide, map_zero]
      change (2 : ℤ) * g.hom x = 0 at h2
      exact (mul_eq_zero.mp h2).resolve_left (by decide)
    rw [hg, S.map_zero]
  · let q : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2) :=
      ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap
    have h0 : S.map q = 0 := hO.eq_zero_left ((ObjectProperty.singleton_iff Z0 Z0).mpr rfl)
      ((ObjectProperty.singleton_iff Z2 Z2).mpr rfl) (S.map q)
    have hq0 : q = 0 := S.map_injective (by rw [h0, Functor.map_zero])
    have h1 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hq0) (1 : ℤ)
    exact absurd h1 (by decide)

/-- **Positive `[Nontrivial]` Calabi–Yau collapse witness**: on
`GradedObjectWithShift (2 : ZMod 4) (FGModuleCat.{0} ℚ)`, the even- and odd-supported subcategories
collapse via the $0$-Calabi–Yau Serre functor `idSerreFunctorGradedFGModuleCat ℚ (2 : ZMod 4)` to a
nontrivial orthogonal pair. -/
theorem isOrthogonalPair_evenOdd_gradedFGModuleCat_of_isCalabiYau :
    let G := GradedObjectWithShift (2 : ZMod 4) (FGModuleCat.{0} ℚ)
    let evenProp : ObjectProperty G := fun X ↦ IsZero (X 1) ∧ IsZero (X 3)
    let oddProp : ObjectProperty G := fun X ↦ IsZero (X 0) ∧ IsZero (X 2)
    IsOrthogonalPair evenProp oddProp ∧ ¬ IsTrivialDecomposition evenProp oddProp := by
  let G := GradedObjectWithShift (2 : ZMod 4) (FGModuleCat.{0} ℚ)
  let evenProp : ObjectProperty G := fun X ↦ IsZero (X 1) ∧ IsZero (X 3)
  let oddProp : ObjectProperty G := fun X ↦ IsZero (X 0) ∧ IsZero (X 2)
  have _ : (idSerreFunctorGradedFGModuleCat.{0, 0} ℚ (2 : ZMod 4)).IsCalabiYau 0 :=
    ⟨⟨⟨(shiftFunctorZero G ℤ).symm⟩⟩⟩
  have hEvenShift : IsStableUnderShift evenProp ℤ := ⟨fun a ↦ ⟨fun X ⟨h1, h3⟩ ↦ by
    have h2a : a • (2 : ZMod 4) = 0 ∨ a • (2 : ZMod 4) = 2 := by
      rw [zsmul_eq_mul]; generalize (a : ZMod 4) = c; fin_cases c <;> decide
    have hm : ∀ b : ZMod 4, b = 1 ∨ b = 3 → b + a • (2 : ZMod 4) = 1 ∨ b + a • (2 : ZMod 4) = 3 :=
      fun b hb ↦ by rcases hb with rfl | rfl <;> rcases h2a with h | h <;> rw [h] <;> decide
    refine ⟨?_, ?_⟩
    · change IsZero (X ((1 : ZMod 4) + a • (2 : ZMod 4)))
      rcases hm 1 (Or.inl rfl) with h | h <;> rw [h] <;> assumption
    · change IsZero (X ((3 : ZMod 4) + a • (2 : ZMod 4)))
      rcases hm 3 (Or.inr rfl) with h | h <;> rw [h] <;> assumption⟩⟩
  have hSemi : IsSemiorthogonalPair evenProp oddProp := ⟨fun X Y hOdd hEven f ↦ by
    funext b; fin_cases b
    · exact hOdd.1.eq_of_src (f 0) 0
    · exact hEven.1.eq_of_tgt (f 1) 0
    · exact hOdd.2.eq_of_src (f 2) 0
    · exact hEven.2.eq_of_tgt (f 3) 0⟩
  have hOrtho : IsOrthogonalPair evenProp oddProp :=
    isOrthogonalPair_of_isCalabiYau (idSerreFunctorGradedFGModuleCat.{0, 0} ℚ (2 : ZMod 4))
      0 evenProp oddProp
  refine ⟨hOrtho, fun htriv ↦ ?_⟩
  have hIsoZero : ∀ (i j : ZMod 4), j ≠ i →
      IsZero (((GradedObject.single i).obj (FGModuleCat.of ℚ ℚ) : G) j) := fun i j hne ↦
    IsZero.of_iso (isZero_zero _)
      (HasZeroObject.zeroIsoIsInitial (GradedObject.isInitialSingleObjApply i _ j hne)).symm
  have hNotZero : ∀ i : ZMod 4, ¬ IsZero ((GradedObject.single i).obj (FGModuleCat.of ℚ ℚ) : G) :=
    fun i hZ ↦ not_subsingleton ℚ <| FGModuleCat.isZero_iff_subsingleton.mp <|
      ((GradedObject.eval i).map_isZero hZ).of_iso (GradedObject.singleObjApplyIso i _).symm
  rcases htriv with hA | hB
  · exact hNotZero 0 (hA _ ⟨hIsoZero 0 1 (by decide), hIsoZero 0 3 (by decide)⟩)
  · exact hNotZero 1 (hB _ ⟨hIsoZero 1 0 (by decide), hIsoZero 1 2 (by decide)⟩)

end ObjectProperty

namespace ObjectProperty

section BoundedDerivedRatIndecomposability

variable [HasDerivedCategory.{w} (FGModuleCat.{0} ℚ)]

private lemma single_hom_eq_zero_of_ne {n m : ℤ} (hnm : n ≠ m) (V W : FGModuleCat.{0} ℚ)
    (f : (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) n).obj V ⟶
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) m).obj W) : f = 0 := by
  apply DerivedCategory.Bounded.ι.map_injective; rw [Functor.map_zero]
  let g : (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) n).obj V ⟶
      (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) m).obj W :=
    DerivedCategory.Bounded.ι.map f
  rcases lt_or_gt_of_ne hnm with h | h
  · exact (DerivedCategory.TStructure.t (C := FGModuleCat.{0} ℚ)).zero_of_isLE_of_isGE g n m h
      inferInstance inferInstance
  · have _ : Projective V := FGModuleCat.projective ℚ V
    exact DerivedCategory.singleFunctor_hom_eq_zero_of_projective h g

/-- **Calabi–Yau `0`-shift duality on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`**. -/
theorem boundedDerivedFGModuleCatRat_shift_duality
    (X Y : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)) :
    (∀ f : X ⟶ Y, f = 0) ↔ ∀ g : Y ⟶ X⟦(0 : ℤ)⟧, g = 0 := by
  have hsym : ∀ A B : DerivedCategory.Bounded (FGModuleCat.{0} ℚ),
      (∀ f : A ⟶ B, f = 0) → ∀ g : B ⟶ A, g = 0 := fun A B hAB g ↦ by
    obtain ⟨IA, HA, ⟨eA⟩⟩ := Triangulated.exists_iso_biproduct_single_fgRat A
    obtain ⟨IB, HB, ⟨eB⟩⟩ := Triangulated.exists_iso_biproduct_single_fgRat B
    let fA : IA → DerivedCategory.Bounded (FGModuleCat.{0} ℚ) := fun i ↦
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) i.1).obj (HA i)
    let fB : IB → DerivedCategory.Bounded (FGModuleCat.{0} ℚ) := fun j ↦
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) j.1).obj (HB j)
    have hcomp : eB.inv ≫ g ≫ eA.hom = 0 := by
      refine biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _ fun i ↦ ?_
      simp only [zero_comp, comp_zero]
      by_cases hji : j.1 = i.1
      · let S := TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) i.1
        let eEq : fB j ≅ S.obj (HB j) := eqToIso (by dsimp [fB, S]; rw [hji])
        let u : S.obj (HB j) ⟶ S.obj (HA i) :=
          eEq.inv ≫ biproduct.ι fB j ≫ eB.inv ≫ g ≫ eA.hom ≫ biproduct.π fA i
        suffices hu : u = 0 by simpa [u, assoc] using congrArg (eEq.hom ≫ ·) hu
        obtain ⟨u₀, hu₀⟩ := (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) i.1).map_surjective
          (DerivedCategory.Bounded.ι.map u)
        have hzero : ∀ v₀ : HA i ⟶ HB j, v₀ = 0 := fun v₀ ↦ by
          let v : A ⟶ B :=
            eA.hom ≫ biproduct.π fA i ≫ S.map v₀ ≫ eEq.inv ≫ biproduct.ι fB j ≫ eB.inv
          have hSv0 : S.map v₀ = 0 := by
            simpa [v, assoc] using congrArg (fun k ↦
              biproduct.ι fA i ≫ eA.inv ≫ k ≫ eB.hom ≫ biproduct.π fB j ≫ eEq.hom) (hAB v)
          exact (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) i.1).map_injective <| by
            rw [Functor.map_zero]
            exact (congrArg DerivedCategory.Bounded.ι.map hSv0).trans
              (DerivedCategory.Bounded.ι.map_zero _ _)
        have hdim : IsZero (HA i) ∨ IsZero (HB j) := by
          by_contra hboth; rw [not_or] at hboth
          have : Nontrivial (HA i) :=
            not_subsingleton_iff_nontrivial.mp (mt FGModuleCat.isZero_iff_subsingleton.mpr hboth.1)
          have : Nontrivial (HB j) :=
            not_subsingleton_iff_nontrivial.mp (mt FGModuleCat.isZero_iff_subsingleton.mpr hboth.2)
          obtain ⟨x, hx⟩ := exists_ne (0 : HA i); obtain ⟨y, hy⟩ := exists_ne (0 : HB j)
          obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hx
          have hx0 := DFunLike.congr_fun
            (congrArg (fun k ↦ k.hom.hom) (hzero (FGModuleCat.ofHom (φ.smulRight y)))) x
          change (φ.smulRight y) x = 0 at hx0
          simp only [LinearMap.smulRight_apply, hφ, one_smul] at hx0
          exact hy hx0
        apply DerivedCategory.Bounded.ι.map_injective; rw [Functor.map_zero, ← hu₀]
        rcases hdim with h | h <;>
          [rw [h.eq_of_tgt u₀ 0, Functor.map_zero]; rw [h.eq_of_src u₀ 0, Functor.map_zero]]
      · exact single_hom_eq_zero_of_ne hji _ _ _
    simpa [assoc] using congrArg (fun k ↦ eB.hom ≫ k ≫ eA.inv) hcomp
  let e0 : X ≅ X⟦(0 : ℤ)⟧ := ((shiftFunctorZero _ ℤ).app X).symm
  exact ⟨fun h g ↦ by simpa [assoc] using congrArg (· ≫ e0.hom) (hsym X Y h (g ≫ e0.inv)),
    fun h f ↦ hsym Y X (fun g ↦ by simpa [assoc] using congrArg (· ≫ e0.inv) (h (g ≫ e0.hom))) f⟩

/-- **Calabi–Yau indecomposability witness on `DerivedCategory.Bounded (FGModuleCat.{0} ℚ)`**:
combining `isTrivialDecomposition_of_shift_duality` and
`isTrivialDecomposition_of_orthogonal_family`, every shift-stable semiorthogonal decomposition of
`DerivedCategory.Bounded (FGModuleCat.{0} ℚ)` is trivial. -/
theorem isTrivialDecomposition_boundedDerivedFGModuleCatRat
    (A B : ObjectProperty (DerivedCategory.Bounded (FGModuleCat.{0} ℚ)))
    [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ] [IsSemiorthogonalDecomposition A B] :
    IsTrivialDecomposition A B := by
  refine isTrivialDecomposition_of_shift_duality (0 : ℤ)
    (fun _ _ ↦ boundedDerivedFGModuleCatRat_shift_duality _ _) (fun A' B' _ _ _ ↦ ?_) A B
  refine isTrivialDecomposition_of_orthogonal_family A' B'
    (fun _ : Unit ↦ Triangulated.bRatLine.{w}) ?_ ?_
  · intro _ _ X Y hX hY rX rY
    have hIso : ∀ {U : DerivedCategory.Bounded (FGModuleCat.{0} ℚ)}, ¬ IsZero U →
        Retract U Triangulated.bRatLine.{w} → Nonempty (U ≅ Triangulated.bRatLine.{w}) := by
      intro U hU r
      let p : Triangulated.bRatLine.{w} ⟶ Triangulated.bRatLine.{w} := r.r ≫ r.i
      obtain ⟨p₀, hp₀⟩ := (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).map_surjective
        (DerivedCategory.Bounded.ι.map p)
      let c : ℚ := p₀.hom.hom 1
      have hp0_eq : p₀ = c • 𝟙 (FGModuleCat.of ℚ ℚ) := FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
        by simpa [c, smul_eq_mul, mul_comm] using map_smul p₀.hom.hom x (1 : ℚ)
      have hc0 : c ≠ 0 := fun hc ↦ hU <| (IsZero.iff_id_eq_zero U).mpr <| by
        have hpz : p = 0 := DerivedCategory.Bounded.ι.map_injective <| by
          rw [Functor.map_zero, ← hp₀, hp0_eq, hc, zero_smul, Functor.map_zero]
        calc 𝟙 U = r.i ≫ p ≫ r.r := by simp [p, assoc, r.retract]
          _ = 0 := by rw [hpz, zero_comp, comp_zero]
      have hpp : p ≫ p = p := by simp [p, assoc, Retract.retract_assoc]
      have hc1 : c = 1 := by
        have hcc : p₀ ≫ p₀ = p₀ :=
          (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).map_injective <| by
            rw [Functor.map_comp, hp₀, ← DerivedCategory.Bounded.ι.map_comp, hpp]
        have h1 := DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom) hcc) (1 : ℚ)
        rw [hp0_eq] at h1
        exact mul_left_cancel₀ hc0 (by simpa [c, smul_eq_mul] using h1)
      have hp1 : p = 𝟙 Triangulated.bRatLine.{w} := DerivedCategory.Bounded.ι.map_injective <| by
        rw [Functor.map_id, ← hp₀, hp0_eq, hc1, one_smul, Functor.map_id]; rfl
      exact ⟨⟨r.i, r.r, r.retract, hp1⟩⟩
    obtain ⟨eX⟩ := hIso hX rX; obtain ⟨eY⟩ := hIso hY rY
    let e0 : Triangulated.bRatLine.{w} ≅ (Triangulated.bRatLine.{w})⟦(0 : ℤ)⟧ :=
      ((shiftFunctorZero _ ℤ).app _).symm
    refine ⟨0, eX.hom ≫ e0.hom ≫ (shiftFunctor _ (0 : ℤ)).map eY.inv, fun h0 ↦ ?_⟩
    have hid : 𝟙 Triangulated.bRatLine.{w} = 0 := by
      simpa [assoc, ← Functor.map_comp] using congrArg (fun k ↦
        eX.inv ≫ k ≫ (shiftFunctor _ (0 : ℤ)).map eY.hom ≫ e0.inv) h0
    exact Triangulated.not_isZero_bRatLine ((IsZero.iff_id_eq_zero _).mpr hid)
  · intro Z hZ
    obtain ⟨I, H, ⟨eZ⟩⟩ := Triangulated.exists_iso_biproduct_single_fgRat Z
    let fZ : I → DerivedCategory.Bounded (FGModuleCat.{0} ℚ) := fun n ↦
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) n.1).obj (H n)
    have hex : ∃ n : I, ¬ IsZero (H n) := by
      by_contra! hall; refine hZ (IsZero.of_iso ?_ eZ)
      rw [IsZero.iff_id_eq_zero, ← biproduct.total]
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [((TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) n.1).map_isZero
          (hall n)).eq_of_tgt (biproduct.π fZ n) 0, zero_comp]
    obtain ⟨n, hn⟩ := hex
    have : Nontrivial (H n) :=
      not_subsingleton_iff_nontrivial.mp (mt FGModuleCat.isZero_iff_subsingleton.mpr hn)
    obtain ⟨x, hx⟩ := exists_ne (0 : H n)
    let f0 : FGModuleCat.of ℚ ℚ ⟶ H n := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (H n) x)
    let eShift : (fZ n)⟦n.1⟧ ≅
        (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (H n) :=
      ((TauCeti.DerivedCategory.Bounded.singleFunctors (FGModuleCat.{0} ℚ)).shiftIso n.1 0 n.1
        (by omega)).app (H n)
    let f : Triangulated.bRatLine.{w} ⟶ Z⟦n.1⟧ :=
      (TauCeti.DerivedCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).map f0 ≫
        eShift.inv ≫ (shiftFunctor _ n.1).map (biproduct.ι fZ n ≫ eZ.inv)
    refine ⟨(), n.1, f, fun hf0 ↦ hx ?_⟩
    have hf0' : (TauCeti.DerivedCategory.Bounded.singleFunctor
        (FGModuleCat.{0} ℚ) 0).map f0 = 0 := by
      have h1 := congrArg (fun k ↦
        k ≫ (shiftFunctor _ n.1).map (eZ.hom ≫ biproduct.π fZ n) ≫ eShift.hom) hf0
      simp only [f, zero_comp, assoc] at h1
      rw [← Functor.map_comp_assoc, assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self,
        Functor.map_id, id_comp, Iso.inv_hom_id, comp_id] at h1
      exact h1
    have hmod0 : f0 = 0 := (DerivedCategory.singleFunctor (FGModuleCat.{0} ℚ) 0).map_injective <| by
      rw [Functor.map_zero]
      exact (congrArg DerivedCategory.Bounded.ι.map hf0').trans
        (DerivedCategory.Bounded.ι.map_zero _ _)
    have hx0 := DFunLike.congr_fun (congrArg (fun k ↦ k.hom.hom) hmod0) (1 : ℚ)
    change (LinearMap.toSpanSingleton ℚ (H n) x) 1 = 0 at hx0
    simpa using hx0

end BoundedDerivedRatIndecomposability

end ObjectProperty

end ConcreteWitnesses

end CategoryTheory
