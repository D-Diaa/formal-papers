module

public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.Monoidal.Transparent
public import TauCeti.CategoryTheory.Linear.FullSubcategory
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Character
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic

import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Müger Centralizers, $S$-Matrix Characters, and Hermitian Orthogonality

Let `C` be a braided fusion category. For any object property `P : ObjectProperty C`, the **Müger
centralizer** `mugerCentralizerProp P` cuts out all objects `Y : C` satisfying
`(β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)` for every `X` with `P X`.

This module proves that every Müger centralizer (and in particular the Müger center
`mugerCenterProp C = mugerCentralizerProp ⊤ = muegerCenterProp C`) spans a fusion subcategory
(`IsFusionSubcategory`), and develops the complex categorical $S$-matrix character theory on
arbitrary braided spherical fusion categories without requiring balancing or positive categorical
dimensions:

1. **Müger centralizer permanence**: `IsFusionSubcategory (mugerCentralizerProp P)`, equivalence
   with `muegerCenterProp C`, and full-subcategory Hopf-link, $S$-matrix, and pseudo-unitarity
   permanence (`hopfLink_fullSubcategory`, `categoricalSMatrix_fullSubcategory_apply`,
   `isPseudoUnitary_fullSubcategory`).
2. **$S$-matrix characters, orthogonality, trivial Müger center, and character completeness**:
   the normalized Hopf-link ring homomorphisms `sMatrixChar T : SplitK0 C →+* ℂ`, triviality of the
   Müger center of a modular category (`nonempty_iso_unit_of_isModularCategory_of_centralizes`),
   Hermitian row/column orthogonality (`sum_categoricalSMatrix_mul_conj_row`,
   `sum_categoricalSMatrix_mul_conj_col`, `categoricalSMatrix_mul_conjTranspose`), and the bijection
   `sMatrixCharEquiv : SimpleClasses C ≃ (SplitK0 C →+* ℂ)`.

## Main declarations

* `CategoryTheory.mugerCentralizerProp`, `CategoryTheory.instIsFusionSubcategoryMugerCentralizer`,
  `CategoryTheory.mugerCenterProp`, `CategoryTheory.mugerCenterProp_eq_muegerCenterProp`,
  `CategoryTheory.instIsFusionSubcategoryMugerCenter`,
  `CategoryTheory.instIsFusionSubcategoryMuegerCenter`.
* `CategoryTheory.hopfLink_fullSubcategory`,
  `CategoryTheory.categoricalSMatrix_fullSubcategory_apply`,
  `CategoryTheory.isPseudoUnitary_fullSubcategory`.
* `CategoryTheory.sMatrix_mul_eq_sum_fusionCoeff`, `CategoryTheory.sMatrixChar`,
  `CategoryTheory.categoricalSMatrix_dual_left`, `CategoryTheory.categoricalSMatrix_dual_right`,
  `CategoryTheory.nonempty_iso_unit_of_isModularCategory_of_centralizes`,
  `CategoryTheory.sum_categoricalSMatrix_mul_conj_row`,
  `CategoryTheory.sum_categoricalSMatrix_mul_conj_col`,
  `CategoryTheory.categoricalSMatrix_mul_conjTranspose`, `CategoryTheory.sMatrixCharEquiv`.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject Matrix ComplexConjugate

universe w w' v u

/-! ### 1. Müger Centralizer Fusion Subcategory and Subcategory $S$-Matrix -/

section MugerCentralizerSubcat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The **Müger centralizer** object property $\mathcal{D}'$ of `P : ObjectProperty C`, consisting
of all objects `Y : C` whose double braiding with every `X` satisfying `P X` is trivial. -/
def mugerCentralizerProp (P : ObjectProperty C) : ObjectProperty C :=
  fun Y ↦ ∀ X : C, P X → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

/-- Definitional unfolding of `mugerCentralizerProp`. -/
theorem mugerCentralizerProp_def (P : ObjectProperty C) :
    mugerCentralizerProp P =
      fun Y ↦ ∀ X : C, P X → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by rfl

/-- Membership characterization of `mugerCentralizerProp P`. -/
@[simp, grind =]
theorem mugerCentralizerProp_iff (P : ObjectProperty C) (Y : C) :
    mugerCentralizerProp P Y ↔
      ∀ X : C, P X → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by rfl

/-- `mugerCentralizerProp P` agrees with `BraidedCategory.braidedCentralizer P`. -/
theorem mugerCentralizerProp_eq_braidedCentralizer (P : ObjectProperty C) :
    mugerCentralizerProp P = BraidedCategory.braidedCentralizer P := by
  ext Y
  simp only [mugerCentralizerProp_iff, BraidedCategory.braidedCentralizer_iff]
  refine forall₂_congr fun X _ ↦ ?_
  rw [BraidedCategory.braidedCentralizes_comm,
    BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding]

/-- `mugerCentralizerProp P` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsMugerCentralizer (P : ObjectProperty C) :
    (mugerCentralizerProp P).IsClosedUnderIsomorphisms := by
  rw [mugerCentralizerProp_eq_braidedCentralizer]
  infer_instance

/-- `mugerCentralizerProp P` contains `𝟙_ C` and is closed under binary tensor products. -/
instance instIsMonoidalMugerCentralizer (P : ObjectProperty C) :
    (mugerCentralizerProp P).IsMonoidal := by
  rw [mugerCentralizerProp_eq_braidedCentralizer]
  infer_instance

variable (C) in
/-- The **Müger center** object property $\mathcal{Z}_2(\mathcal{C}) = \mathcal{C}'$ of a braided
monoidal category `C`, defined as `mugerCentralizerProp ⊤`. -/
def mugerCenterProp : ObjectProperty C :=
  mugerCentralizerProp (⊤ : ObjectProperty C)

/-- Definitional unfolding of `mugerCenterProp`. -/
theorem mugerCenterProp_def :
    mugerCenterProp C = mugerCentralizerProp (⊤ : ObjectProperty C) := by rfl

/-- Membership characterization of `mugerCenterProp C`. -/
@[simp, grind =]
theorem mugerCenterProp_iff (Y : C) :
    mugerCenterProp C Y ↔ ∀ X : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  simp [mugerCenterProp_def]

/-- `mugerCenterProp C` coincides with `muegerCenterProp C`. -/
theorem mugerCenterProp_eq_muegerCenterProp : mugerCenterProp C = muegerCenterProp C := by
  rw [mugerCenterProp_def, mugerCentralizerProp_eq_braidedCentralizer,
    muegerCenterProp_eq_braidedCentralizer_top]

section FusionClosure

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C]

/-- `mugerCentralizerProp P` contains the zero object. -/
instance instContainsZeroMugerCentralizer (P : ObjectProperty C) :
    (mugerCentralizerProp P).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun X _ ↦
    ((tensorLeft X).map_isZero (isZero_zero C)).eq_of_src _ _⟩

/-- `mugerCentralizerProp P` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsMugerCentralizer (P : ObjectProperty C) :
    (mugerCentralizerProp P).IsClosedUnderSubobjects where
  prop_of_mono {Y₁ Y₂} f _ hY₂ X hX := by
    let _ : (tensorLeft X).IsRightAdjoint := ⟨_, ⟨tensorLeftAdjunction X (Xᘁ)⟩⟩
    have _ : Mono (X ◁ f) := (tensorLeft X).map_mono f
    rw [← cancel_mono (X ◁ f), Category.id_comp, ← BraidedCategory.monodromy_hom,
      ← BraidedCategory.monodromy_naturality_right, BraidedCategory.monodromy_hom, hY₂ X hX,
      Category.comp_id]

/-- `mugerCentralizerProp P` is closed under quotients. -/
instance instIsClosedUnderQuotientsMugerCentralizer (P : ObjectProperty C) :
    (mugerCentralizerProp P).IsClosedUnderQuotients where
  prop_of_epi {Y₁ Y₂} f _ hY₁ X hX := by
    let _ : (tensorLeft X).IsLeftAdjoint := ⟨_, ⟨tensorLeftAdjunction (ᘁX) X⟩⟩
    have _ : Epi (X ◁ f) := (tensorLeft X).map_epi f
    rw [← cancel_epi (X ◁ f), Category.comp_id, ← BraidedCategory.monodromy_hom,
      BraidedCategory.monodromy_naturality_right, BraidedCategory.monodromy_hom, hY₁ X hX,
      Category.id_comp]

/-- `mugerCentralizerProp P` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsMugerCentralizer (P : ObjectProperty C) :
    (mugerCentralizerProp P).IsClosedUnderBinaryProducts :=
  (mugerCentralizerProp P).isClosedUnderBinaryProducts_of_prop_biprod fun Y₁ Y₂ hY₁ hY₂ X hX ↦ by
    let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    have htot : (X ◁ biprod.fst) ≫ (X ◁ biprod.inl) +
        (X ◁ biprod.snd) ≫ (X ◁ biprod.inr) = 𝟙 (X ⊗ (Y₁ ⊞ Y₂)) := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← MonoidalPreadditive.whiskerLeft_add,
        biprod.total, whiskerLeft_id]
    calc (β_ X (Y₁ ⊞ Y₂)).hom ≫ (β_ (Y₁ ⊞ Y₂) X).hom
        = 𝟙 (X ⊗ (Y₁ ⊞ Y₂)) ≫ (monodromy X (Y₁ ⊞ Y₂)).hom := by
            rw [Category.id_comp, monodromy_hom]
      _ = ((X ◁ biprod.fst) ≫ (X ◁ biprod.inl) +
            (X ◁ biprod.snd) ≫ (X ◁ biprod.inr)) ≫ (monodromy X (Y₁ ⊞ Y₂)).hom := by
            rw [htot]
      _ = (X ◁ biprod.fst) ≫ ((X ◁ biprod.inl) ≫ (monodromy X (Y₁ ⊞ Y₂)).hom) +
            (X ◁ biprod.snd) ≫ ((X ◁ biprod.inr) ≫ (monodromy X (Y₁ ⊞ Y₂)).hom) := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = (X ◁ biprod.fst) ≫ (monodromy X Y₁).hom ≫ (X ◁ biprod.inl) +
            (X ◁ biprod.snd) ≫ (monodromy X Y₂).hom ≫ (X ◁ biprod.inr) := by
            rw [monodromy_naturality_right, monodromy_naturality_right]
      _ = 𝟙 (X ⊗ (Y₁ ⊞ Y₂)) := by
            rw [monodromy_hom, monodromy_hom, hY₁ X hX, hY₂ X hX, Category.id_comp,
              Category.id_comp, htot]

/-- `mugerCentralizerProp P` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsMugerCentralizer (P : ObjectProperty C) :
    (mugerCentralizerProp P).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The Müger centralizer `mugerCentralizerProp P` of any object property `P` in an abelian
preadditive-monoidal braided rigid category is a fusion subcategory. -/
instance instIsFusionSubcategoryMugerCentralizer (P : ObjectProperty C) :
    IsFusionSubcategory (mugerCentralizerProp P) where
  prop_rightDual _ hY X hX :=
    BraidedCategory.BraidedCentralizes.rightDual_right (hY X hX)
  prop_leftDual _ hY X hX :=
    BraidedCategory.BraidedCentralizes.leftDual_right (hY X hX)

/-- The Müger center `mugerCenterProp C` is a fusion subcategory of `C`. -/
instance instIsFusionSubcategoryMugerCenter : IsFusionSubcategory (mugerCenterProp C) := by
  rw [mugerCenterProp_def]
  infer_instance

/-- The transparent Müger center `muegerCenterProp C` is a fusion subcategory of `C`. -/
instance instIsFusionSubcategoryMuegerCenter : IsFusionSubcategory (muegerCenterProp C) := by
  rw [← mugerCenterProp_eq_muegerCenterProp]
  infer_instance

end FusionClosure

end MugerCentralizerSubcat

section FullSubcategorySMatrix

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (P : ObjectProperty C) [IsFusionSubcategory P]

attribute [local instance] fullSubcategoryRigidCategory fullSubcategoryPivotalCategory

/-- Categorical Hopf links in a fusion subcategory agree with ambient categorical Hopf links. -/
theorem hopfLink_fullSubcategory [BraidedCategory C] [PivotalCategory C] [SphericalCategory C]
    (X Y : P.FullSubcategory) :
    (hopfLink X Y).hom = hopfLink X.obj Y.obj := by
  rw [hopfLink_def, hopfLink_def, trace_eq_leftTrace, trace_eq_leftTrace,
    leftTrace_fullSubcategory P]
  rfl

/-- Entries of the categorical $S$-matrix of a fusion subcategory `P.FullSubcategory` agree with
ambient $S$-matrix entries under `simpleClassesFullSubcategoryEquiv P`. -/
theorem categoricalSMatrix_fullSubcategory_apply (k : Type w') [Field k] [IsAlgClosed k]
    [Abelian C] [Linear k C] [BraidedCategory C] [PivotalCategory C] [SphericalCategory C]
    [Simple (𝟙_ C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (S T : SimpleClasses P.FullSubcategory) :
    categoricalSMatrix k P.FullSubcategory S T =
      categoricalSMatrix k C (simpleClassesFullSubcategoryEquiv P S).1
        (simpleClassesFullSubcategoryEquiv P T).1 := by
  rw [categoricalSMatrix_apply, categoricalSMatrix_apply]
  apply (endAlgEquivOfSimple_apply_eq_iff (k := k)
    (End.of (hopfLink S.repr T.repr)) _).mpr
  apply ObjectProperty.hom_ext
  change (hopfLink S.repr T.repr).hom =
    (endAlgEquivOfSimple k (𝟙_ C)
      (End.of (hopfLink (simpleClassesFullSubcategoryEquiv P S).1.repr
        (simpleClassesFullSubcategoryEquiv P T).1.repr)) • 𝟙 (𝟙_ P.FullSubcategory)).hom
  rw [hopfLink_fullSubcategory P, ObjectProperty.smul_hom]
  have heq := hopfLink_eq_of_iso (simpleClassesFullSubcategoryEquivReprIso P S)
    (simpleClassesFullSubcategoryEquivReprIso P T)
  exact heq.symm.trans (endAlgEquivOfSimple_smul_id (k := k) (C := C) (End.of _)).symm

/-- Every fusion subcategory of a complex pivotal pseudo-unitary fusion category is
pseudo-unitary. -/
theorem isPseudoUnitary_fullSubcategory [Abelian C] [MonoidalPreadditive C] [PivotalCategory C]
    [Linear ℂ C] [MonoidalLinear ℂ C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
    [Fintype (SimpleClasses C)] [IsPseudoUnitary.{w} C] :
    IsPseudoUnitary.{w} P.FullSubcategory := by
  rw [isPseudoUnitary_iff_norm_leftDim_eq]
  intro X hX
  let _ : Simple X.obj := (simple_iff_simple_obj X).1 hX
  have hl : endAlgEquivOfSimple ℂ (𝟙_ P.FullSubcategory) (End.of (leftDim X)) =
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X.obj)) := by
    apply (endAlgEquivOfSimple_apply_eq_iff (k := ℂ) (End.of (leftDim X)) _).mpr
    apply ObjectProperty.hom_ext
    change (leftDim X).hom =
      (endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (leftDim X.obj)) • 𝟙 (𝟙_ P.FullSubcategory)).hom
    rw [leftDim_fullSubcategory P, ObjectProperty.smul_hom]
    exact (endAlgEquivOfSimple_smul_id (k := ℂ) (C := C) (End.of (leftDim X.obj))).symm
  rw [hl, (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) X.obj,
    frobeniusPerronDim_fullSubcategory_eq P ℂ X]

end FullSubcategorySMatrix

/-! ### 2. $S$-Matrix Characters, Orthogonality, Trivial Müger Center, and Completeness -/

section PartialTraceHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

private def genLeftPartialTrace (X Y Z : C) (h : X ⊗ Y ⟶ X ⊗ Z) : Y ⟶ Z :=
  (λ_ Y).inv ≫ (@coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ▷ Y) ≫
    (α_ Xᘁ X Y).hom ≫ (Xᘁ ◁ h) ≫ (α_ Xᘁ X Z).inv ≫ (ε_ X Xᘁ ▷ Z) ≫ (λ_ Z).hom

private abbrev leftPartialTrace (X Y : C) (h : X ⊗ Y ⟶ X ⊗ Y) : Y ⟶ Y :=
  genLeftPartialTrace X Y Y h

private lemma leftTrace_eq_leftTrace_leftPartialTrace {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    leftTrace h = leftTrace (leftPartialTrace X Y h) :=
  leftTrace_tensorObj h

private lemma leftPartialTrace_conj_whiskerLeft {X Y Z : C} (f : Y ⟶ Z) (g : X ⊗ Z ⟶ X ⊗ Z)
    (m : Z ⟶ Y) :
    leftPartialTrace X Y ((X ◁ f) ≫ g ≫ (X ◁ m)) = f ≫ leftPartialTrace X Z g ≫ m := by
  dsimp only [leftPartialTrace, genLeftPartialTrace]
  simp only [whiskerLeft_comp, assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

private lemma leftPartialTrace_whiskerRight_conj {X Y Z : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    leftPartialTrace X (Y ⊗ Z) ((α_ X Y Z).inv ≫ (h ▷ Z) ≫ (α_ X Y Z).hom) =
      leftPartialTrace X Y h ▷ Z := by
  simp only [leftPartialTrace, genLeftPartialTrace, whiskerLeft_comp, comp_whiskerRight, assoc]
  monoidal

end PartialTraceHelpers

section TrivialMugerCenter

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C] [Simple (𝟙_ C)]
  [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- Symmetry of the categorical $S$-matrix: `S_{X, Y} = S_{Y, X}`. -/
theorem categoricalSMatrix_symm (S T : SimpleClasses C) :
    categoricalSMatrix k C S T = categoricalSMatrix k C T S := by
  simp only [categoricalSMatrix_apply, hopfLink_symm]

/-- **Triviality of the Müger center of a modular category**: in any $k$-linear modular category
`C`, any simple object `Z : C` that braided-centralizes every object of `C` is isomorphic to the
tensor unit `𝟙_ C`. -/
theorem nonempty_iso_unit_of_isModularCategory_of_centralizes
    [Fintype (SimpleClasses C)] [IsModularCategory k C]
    (Z : C) [Simple Z] (hZ : ∀ Y : C, (β_ Z Y).hom ≫ (β_ Y Z).hom = 𝟙 (Z ⊗ Y)) :
    Nonempty (Z ≅ 𝟙_ C) := by
  classical
  let cZ : SimpleClasses C := SimpleClasses.classOf Z
  let c1 : SimpleClasses C := SimpleClasses.classOf (𝟙_ C)
  suffices heq : cZ = c1 by
    obtain ⟨e⟩ := (SimpleClasses.eq_iff_nonempty_iso cZ c1).mp heq
    exact ⟨(SimpleClasses.classOfReprIso Z).symm ≪≫ e ≪≫ SimpleClasses.classOfReprIso (𝟙_ C)⟩
  by_contra hne
  let dZ : k := endAlgEquivOfSimple k (𝟙_ C) (End.of (quantumDim Z))
  have hrow (T : SimpleClasses C) :
      categoricalSMatrix k C cZ T = dZ * categoricalSMatrix k C c1 T := by
    simp only [categoricalSMatrix_apply]
    rw [hopfLink_eq_of_iso (SimpleClasses.classOfReprIso Z) (Iso.refl T.repr),
      hopfLink_eq_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)) (Iso.refl T.repr),
      hopfLink_unit_left, hopfLink_def, hZ T.repr, trace_id, quantumDim_eq_leftDim,
      quantumDim_eq_leftDim, leftDim_tensor_eq_comp_of_braided]
    have hdZ : dZ • 𝟙 (𝟙_ C) = leftDim Z :=
      (endAlgEquivOfSimple_smul_id (k := k) (C := C) (End.of (quantumDim Z))).trans
        (by rw [quantumDim_eq_leftDim])
    rw [← hdZ, Linear.smul_comp, Category.id_comp, End.of_smul, map_smul, smul_eq_mul]
  let v : SimpleClasses C → k := Pi.single cZ 1 - dZ • Pi.single c1 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := congrFun hv0 cZ
    simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      smul_zero, sub_zero, Pi.zero_apply, one_ne_zero] at h1
  have hvm : Matrix.vecMul v (categoricalSMatrix k C) = 0 := by
    ext T
    simp only [v, Matrix.vecMul, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [Finset.sum_eq_single cZ
        (fun S _ hS ↦ by simp only [Pi.single_eq_of_ne hS, zero_mul])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single c1
        (fun S _ hS ↦ by simp only [Pi.single_eq_of_ne hS, mul_zero, zero_mul])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Pi.single_eq_same, one_mul, mul_one, hrow T, sub_self]
  have hdet : (categoricalSMatrix k C).det ≠ 0 := (isModularCategory_iff k C).mp inferInstance
  exact hv_ne (Matrix.eq_zero_of_vecMul_eq_zero hdet hvm)

end TrivialMugerCenter

section BraidedHopfHelpers

private lemma doubleBraiding_tensor_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (A B Y : C) :
    (α_ A B Y).inv ≫ (β_ (A ⊗ B) Y).hom ≫ (β_ Y (A ⊗ B)).hom ≫ (α_ A B Y).hom =
      (A ◁ (β_ B Y).hom) ≫ (α_ A Y B).inv ≫ (((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B) ≫
        (α_ A Y B).hom ≫ (A ◁ (β_ Y B).hom) := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, comp_id,
    comp_whiskerRight_assoc]

private lemma hopfLink_biprod_left {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] [PivotalCategory C]
    [SphericalCategory C] (A₁ A₂ Y : C) :
    hopfLink (A₁ ⊞ A₂) Y = hopfLink A₁ Y + hopfLink A₂ Y := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let e : (A₁ ⊞ A₂) ⊗ Y ≅ (A₁ ⊗ Y) ⊞ (A₂ ⊗ Y) :=
    { hom := biprod.lift (biprod.fst ▷ Y) (biprod.snd ▷ Y)
      inv := biprod.desc (biprod.inl ▷ Y) (biprod.inr ▷ Y)
      hom_inv_id := by
        simp only [biprod.lift_desc, ← comp_whiskerRight,
          ← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [← comp_whiskerRight, MonoidalPreadditive.zero_whiskerRight] }
  have hconj :
      e.inv ≫ ((β_ (A₁ ⊞ A₂) Y).hom ≫ (β_ Y (A₁ ⊞ A₂)).hom) ≫ e.hom =
        biprod.map ((β_ A₁ Y).hom ≫ (β_ Y A₁).hom) ((β_ A₂ Y).hom ≫ (β_ Y A₂).hom) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [e, assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
        biprod.lift_snd, braiding_naturality_left_assoc, braiding_naturality_right_assoc,
        ← comp_whiskerRight, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        id_whiskerRight, MonoidalPreadditive.zero_whiskerRight, comp_id, comp_zero,
        biprod.inl_map_assoc, biprod.inr_map_assoc]
  rw [hopfLink_def, hopfLink_def, hopfLink_def, ← trace_conj e, hconj, trace_biprod_map]

private lemma leftDimChar_simple_ne_zero {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w} C] (T : SimpleClasses C) :
    SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) ≠ 0 := by
  intro h0
  have h1 := SplitK0.leftDimChar_of_smul_id.{w} ℂ T.repr
  rw [h0, zero_smul] at h1
  exact leftDim_ne_zero_of_simple (k := ℂ) T.repr h1.symm

private lemma leftDimChar_conj_self {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
    [Finite (SimpleClasses C)] (x : SplitK0.{w} C) :
    conj (SplitK0.leftDimChar.{w} ℂ C x) = SplitK0.leftDimChar.{w} ℂ C x := by
  rw [← SplitK0.rightDimChar_apply_eq_conj, SplitK0.leftDimChar_eq_rightDimChar]

private lemma leftDimChar_dual_simple {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategory C] [SphericalCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
    (S : SimpleClasses C) :
    SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.dual.repr) =
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) := by
  rw [SplitK0.of_congr (SimpleClasses.dualReprIso S), ← SplitK0.dual_of, SplitK0.leftDimChar_dual,
    SplitK0.leftDimChar_eq_rightDimChar]

private lemma fusionCoeff_comm {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] (U V W : SimpleClasses C) :
    fusionCoeff ℂ U V W = fusionCoeff ℂ V U W := by
  rw [fusionCoeff_eq_simpleMultiplicities, fusionCoeff_eq_simpleMultiplicities]
  exact congrFun (congrArg DFunLike.coe (simpleMultiplicities_eq_of_iso (β_ U.repr V.repr))) W

private lemma leftDimChar_sq_eq_fpDim_sq {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
    [Fintype (SimpleClasses C)] [IsPseudoUnitary.{w} C] (S : SimpleClasses C) :
    SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) ^ 2 =
      (frobeniusPerronDim.{w} ℂ S.repr : ℂ) ^ 2 := by
  have hnorm : ‖SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)‖ =
      frobeniusPerronDim.{w} ℂ S.repr := by
    rw [SplitK0.leftDimChar_of]
    exact (isPseudoUnitary_iff_norm_leftDim_eq.1 ‹IsPseudoUnitary.{w} C›) S.repr
  have hmul := Complex.mul_conj (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr))
  rw [leftDimChar_conj_self, ← sq, Complex.normSq_eq_norm_sq, hnorm, Complex.ofReal_pow] at hmul
  exact hmul

end BraidedHopfHelpers

section SMatrixCharacters

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w} C]

private lemma hopfLink_tensor_left_simple (A B Y : C) [Simple Y] :
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink (A ⊗ B) Y)) *
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of Y) =
    endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A Y)) *
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink B Y)) := by
  let c : ℂ :=
    endAlgEquivOfSimple ℂ Y (End.of (leftPartialTrace A Y ((β_ A Y).hom ≫ (β_ Y A).hom)))
  have hc : leftPartialTrace A Y ((β_ A Y).hom ≫ (β_ Y A).hom) = c • 𝟙 Y :=
    (endAlgEquivOfSimple_smul_id (k := ℂ)
      (End.of (leftPartialTrace A Y ((β_ A Y).hom ≫ (β_ Y A).hom)))).symm
  have hAY : hopfLink A Y = c • leftDim Y := by
    rw [hopfLink_def, trace_eq_leftTrace, leftTrace_eq_leftTrace_leftPartialTrace, hc,
      leftTrace_smul, leftTrace_id]
  have hreassoc :
      (A ◁ (β_ B Y).hom) ≫ (α_ A Y B).inv ≫ (((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B) ≫
          (α_ A Y B).hom ≫ (A ◁ (β_ Y B).hom) =
        (A ◁ (β_ B Y).hom) ≫
          ((α_ A Y B).inv ≫ (((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B) ≫ (α_ A Y B).hom) ≫
          (A ◁ (β_ Y B).hom) := by simp only [assoc]
  have hABY : hopfLink (A ⊗ B) Y = c • hopfLink B Y := by
    rw [hopfLink_def, ← trace_conj (α_ A B Y), assoc, doubleBraiding_tensor_left, hreassoc,
      trace_eq_leftTrace, leftTrace_eq_leftTrace_leftPartialTrace,
      leftPartialTrace_conj_whiskerLeft, leftPartialTrace_whiskerRight_conj, hc,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
      id_comp, ← trace_eq_leftTrace, trace_smul, hopfLink_def]
  rw [SplitK0.leftDimChar_of, hAY, hABY, End.of_smul, End.of_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The normalized Hopf-link ring homomorphism `sMatrixChar T : SplitK0 C →+* ℂ` associated with a
simple isomorphism class `T : SimpleClasses C`, sending `[X]` to `s_{X, T} / d_L(T)`. -/
def sMatrixChar [IsFiniteSemisimpleCategory C] (T : SimpleClasses C) : SplitK0.{w} C →+* ℂ :=
  let dT : ℂ := SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr)
  have hdT : dT ≠ 0 := leftDimChar_simple_ne_zero.{w} T
  SplitK0.liftRingHom
    { obj := fun X ↦ endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink X T.repr)) / dT
      map_iso := fun _ _ e ↦ by rw [hopfLink_eq_of_iso e (Iso.refl T.repr)]
      map_biprod := fun X₁ X₂ ↦ by
        rw [hopfLink_biprod_left, End.of_add, map_add, add_div] }
    (by
      dsimp only [dT]
      rw [hopfLink_unit_left, quantumDim_eq_leftDim, ← SplitK0.leftDimChar_of.{w} ℂ T.repr,
        div_self hdT])
    (fun A B ↦ by
      have hdT' : SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) ≠ 0 := hdT
      change endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink (A ⊗ B) T.repr)) /
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) =
        (endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A T.repr)) /
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr)) *
        (endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink B T.repr)) /
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr))
      rw [div_mul_div_comm, div_eq_div_iff hdT' (mul_ne_zero hdT' hdT')]
      have h := hopfLink_tensor_left_simple.{w} A B T.repr
      linear_combination (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr)) * h)

/-- Evaluation of `sMatrixChar T` on `SplitK0.of X`. -/
@[simp]
theorem sMatrixChar_of [IsFiniteSemisimpleCategory C] (T : SimpleClasses C) (X : C) :
    sMatrixChar.{w} T (SplitK0.of X) =
      endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink X T.repr)) /
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) :=
  SplitK0.liftRingHom_of _ _ _ X

/-- Evaluation of `sMatrixChar T` on a simple basis element `SplitK0.simpleBasis C S`. -/
theorem sMatrixChar_simpleBasis [IsFiniteSemisimpleCategory C] (T S : SimpleClasses C) :
    sMatrixChar.{w} T (SplitK0.simpleBasis C S) =
      categoricalSMatrix ℂ C S T / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) := by
  rw [SplitK0.simpleBasis_apply, sMatrixChar_of, categoricalSMatrix_apply]

/-- First-row evaluation of the categorical $S$-matrix: `S_{1, S} = d_L(S)`. -/
theorem categoricalSMatrix_unit_left (S : SimpleClasses C) :
    categoricalSMatrix ℂ C (SimpleClasses.classOf (𝟙_ C)) S =
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) := by
  rw [categoricalSMatrix_apply,
    hopfLink_eq_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)) (Iso.refl S.repr),
    hopfLink_unit_left, quantumDim_eq_leftDim, ← SplitK0.leftDimChar_of]

/-- First-column evaluation of the categorical $S$-matrix: `S_{S, 1} = d_L(S)`. -/
theorem categoricalSMatrix_unit_right (S : SimpleClasses C) :
    categoricalSMatrix ℂ C S (SimpleClasses.classOf (𝟙_ C)) =
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr) := by
  rw [categoricalSMatrix_symm ℂ, categoricalSMatrix_unit_left]

/-- Complex conjugation of $S$-matrix entries corresponds to duality in the left index. -/
theorem categoricalSMatrix_dual_left [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    (A T : SimpleClasses C) :
    categoricalSMatrix ℂ C A.dual T = conj (categoricalSMatrix ℂ C A T) := by
  have hdT := leftDimChar_simple_ne_zero.{w} T
  have h := SplitK0.ringHom_apply_simpleBasis_dual ℂ (sMatrixChar.{w} T) A
  rw [sMatrixChar_simpleBasis, sMatrixChar_simpleBasis, map_div₀, leftDimChar_conj_self] at h
  exact (div_left_inj₀ hdT).mp h

/-- Complex conjugation of $S$-matrix entries corresponds to duality in the right index. -/
theorem categoricalSMatrix_dual_right [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
    (A T : SimpleClasses C) :
    categoricalSMatrix ℂ C A T.dual = conj (categoricalSMatrix ℂ C A T) := by
  rw [categoricalSMatrix_symm ℂ A T.dual, categoricalSMatrix_dual_left.{w},
    categoricalSMatrix_symm ℂ T A]

section FiniteSimpleClasses

variable [IsFiniteSemisimpleCategory C] [Fintype (SimpleClasses C)]

/-- **$S$-matrix character equation**: for all simple classes `A, B, T`,
`S_{A, T} * S_{B, T} = d_L(T) * ∑ M, N_{A, B}^M * S_{M, T}`. -/
theorem sMatrix_mul_eq_sum_fusionCoeff (A B T : SimpleClasses C) :
    categoricalSMatrix ℂ C A T * categoricalSMatrix ℂ C B T =
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) *
        ∑ M : SimpleClasses C, (fusionCoeff ℂ A B M : ℂ) * categoricalSMatrix ℂ C M T := by
  have hdT := leftDimChar_simple_ne_zero.{w} T
  have h := congrArg (sMatrixChar.{w} T)
    (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ A B)
  simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast,
    sMatrixChar_simpleBasis] at h
  have h2 := congrArg (· * SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) ^ 2) h
  rw [Finset.sum_mul] at h2
  calc categoricalSMatrix ℂ C A T * categoricalSMatrix ℂ C B T
      = (categoricalSMatrix ℂ C A T / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr)) *
          (categoricalSMatrix ℂ C B T / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr)) *
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr) ^ 2 := by field_simp [hdT]
    _ = _ := by
        rw [h2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun M _ ↦ by field_simp [hdT]

private lemma sum_fusionCoeff_left_mul_leftDimChar (A M : SimpleClasses C) :
    ∑ X : SimpleClasses C,
        (fusionCoeff ℂ A X M : ℂ) * SplitK0.leftDimChar.{w} ℂ C (SplitK0.of X.repr) =
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of A.repr) *
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of M.repr) := by
  have h := congrArg (SplitK0.leftDimChar.{w} ℂ C)
    (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ A.dual M)
  simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast,
    SplitK0.simpleBasis_apply] at h
  rw [leftDimChar_dual_simple] at h
  refine (Finset.sum_congr rfl fun X _ ↦ ?_).trans h.symm
  congr 1
  exact Nat.cast_inj.mpr (fusionCoeff_dual_left ℂ A M X).symm

private lemma weighted_sMatrix_sum_eq_zero_of_ne_unit [IsModularCategory ℂ C]
    {M : SimpleClasses C} (hM : M ≠ SimpleClasses.classOf (𝟙_ C)) :
    ∑ X : SimpleClasses C,
      SplitK0.leftDimChar.{w} ℂ C (SplitK0.of X.repr) * categoricalSMatrix ℂ C M X = 0 := by
  classical
  by_contra hne
  let d (S : SimpleClasses C) : ℂ := SplitK0.leftDimChar.{w} ℂ C (SplitK0.of S.repr)
  have hcol (A : SimpleClasses C) : categoricalSMatrix ℂ C A M = d A * d M := by
    refine mul_right_cancel₀ hne ?_
    calc categoricalSMatrix ℂ C A M * ∑ X, d X * categoricalSMatrix ℂ C M X
        = ∑ X, d X * (categoricalSMatrix ℂ C A M * categoricalSMatrix ℂ C X M) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ ↦ by
              rw [categoricalSMatrix_symm ℂ M X]; ring
      _ = ∑ X, d X * (d M * ∑ K, (fusionCoeff ℂ A X K : ℂ) * categoricalSMatrix ℂ C K M) :=
            Finset.sum_congr rfl fun X _ ↦ by rw [sMatrix_mul_eq_sum_fusionCoeff.{w} A X M]
      _ = d M * ∑ K, categoricalSMatrix ℂ C K M * ∑ X, (fusionCoeff ℂ A X K : ℂ) * d X := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun X _ ↦ by ring
      _ = d A * d M * ∑ K, d K * categoricalSMatrix ℂ C M K := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            rw [sum_fusionCoeff_left_mul_leftDimChar.{w} A K, categoricalSMatrix_symm ℂ K M]
            dsimp only [d]
            ring
  let v : SimpleClasses C → ℂ :=
    Pi.single M 1 - d M • Pi.single (SimpleClasses.classOf (𝟙_ C)) 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := congrFun hv0 M
    simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hM,
      smul_zero, sub_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hmv : (categoricalSMatrix ℂ C).mulVec v = 0 := by
    ext A
    simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [Finset.sum_eq_single M
        (fun S _ hS ↦ by simp only [Pi.single_eq_of_ne hS, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (SimpleClasses.classOf (𝟙_ C))
        (fun S _ hS ↦ by simp only [Pi.single_eq_of_ne hS, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Pi.single_eq_same, mul_one, hcol A, categoricalSMatrix_unit_right.{w} A, d]
    ring
  exact hv_ne
    (Matrix.eq_zero_of_mulVec_eq_zero ((isModularCategory_iff ℂ C).mp inferInstance) hmv)

/-- **Row Hermitian orthogonality of the categorical $S$-matrix**: in a complex pseudo-unitary
modular category, rows of `categoricalSMatrix ℂ C` are orthogonal with squared norm
`frobeniusPerronGlobalDim ℂ C`. -/
theorem sum_categoricalSMatrix_mul_conj_row [DecidableEq (SimpleClasses C)]
    (S₁ S₂ : SimpleClasses C) [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    ∑ X : SimpleClasses C,
        categoricalSMatrix ℂ C S₁ X * conj (categoricalSMatrix ℂ C S₂ X) =
      if S₁ = S₂ then (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) else 0 := by
  calc ∑ X : SimpleClasses C, categoricalSMatrix ℂ C S₁ X * conj (categoricalSMatrix ℂ C S₂ X)
      = ∑ X : SimpleClasses C, categoricalSMatrix ℂ C S₁ X * categoricalSMatrix ℂ C S₂.dual X :=
          Finset.sum_congr rfl fun X _ ↦ by rw [categoricalSMatrix_dual_left.{w}]
    _ = ∑ X : SimpleClasses C, SplitK0.leftDimChar.{w} ℂ C (SplitK0.of X.repr) *
          ∑ M : SimpleClasses C, (fusionCoeff ℂ S₁ S₂.dual M : ℂ) * categoricalSMatrix ℂ C M X :=
          Finset.sum_congr rfl fun X _ ↦ sMatrix_mul_eq_sum_fusionCoeff.{w} S₁ S₂.dual X
    _ = ∑ M : SimpleClasses C, (fusionCoeff ℂ S₁ S₂.dual M : ℂ) *
          ∑ X : SimpleClasses C,
            SplitK0.leftDimChar.{w} ℂ C (SplitK0.of X.repr) * categoricalSMatrix ℂ C M X := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (fusionCoeff ℂ S₁ S₂.dual (SimpleClasses.classOf (𝟙_ C)) : ℂ) *
          ∑ X : SimpleClasses C, SplitK0.leftDimChar.{w} ℂ C (SplitK0.of X.repr) *
            categoricalSMatrix ℂ C (SimpleClasses.classOf (𝟙_ C)) X := by
          rw [Finset.sum_eq_single (SimpleClasses.classOf (𝟙_ C))]
          · intro M _ hM
            rw [weighted_sMatrix_sum_eq_zero_of_ne_unit.{w} hM, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
    _ = if S₁ = S₂ then (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) else 0 := by
          rw [fusionCoeff_classOf_unit, SimpleClasses.dual_dual]
          have h1 : ∑ X : SimpleClasses C, SplitK0.leftDimChar.{w} ℂ C (SplitK0.of X.repr) *
              categoricalSMatrix ℂ C (SimpleClasses.classOf (𝟙_ C)) X =
              (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) := by
            rw [frobeniusPerronGlobalDim_def, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [categoricalSMatrix_unit_left, ← sq, leftDimChar_sq_eq_fpDim_sq, Complex.ofReal_pow]
          rw [h1]
          by_cases h : S₁ = S₂ <;> simp [h]

/-- **Column Hermitian orthogonality of the categorical $S$-matrix**: in a complex pseudo-unitary
modular category, columns of `categoricalSMatrix ℂ C` are orthogonal with squared norm
`frobeniusPerronGlobalDim ℂ C`. -/
theorem sum_categoricalSMatrix_mul_conj_col [DecidableEq (SimpleClasses C)]
    (T₁ T₂ : SimpleClasses C) [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    ∑ X : SimpleClasses C,
        categoricalSMatrix ℂ C X T₁ * conj (categoricalSMatrix ℂ C X T₂) =
      if T₁ = T₂ then (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) else 0 := by
  simp_rw [categoricalSMatrix_symm ℂ _ T₁, categoricalSMatrix_symm ℂ _ T₂]
  exact sum_categoricalSMatrix_mul_conj_row.{w} T₁ T₂

variable (C) in
/-- Matrix form of $S$-matrix Hermitian orthogonality: `S * Sᴴ = FPdim(C) • 1`. -/
theorem categoricalSMatrix_mul_conjTranspose [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    [DecidableEq (SimpleClasses C)] :
    categoricalSMatrix ℂ C * (categoricalSMatrix ℂ C)ᴴ =
      (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) •
        (1 : Matrix (SimpleClasses C) (SimpleClasses C) ℂ) := by
  ext S₁ S₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact sum_categoricalSMatrix_mul_conj_row.{w} S₁ S₂

variable (C) in
/-- Injectivity of `sMatrixChar` on simple isomorphism classes of a complex pseudo-unitary modular
category. -/
theorem sMatrixChar_injective [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    Function.Injective (sMatrixChar.{w} (C := C)) := by
  classical
  intro T₁ T₂ h
  by_contra hne
  have hcol : ∀ X : SimpleClasses C,
      categoricalSMatrix ℂ C X T₁ / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T₁.repr) =
        categoricalSMatrix ℂ C X T₂ / SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T₂.repr) := fun X ↦ by
    simpa only [sMatrixChar_simpleBasis] using DFunLike.congr_fun h (SplitK0.simpleBasis C X)
  have horth := sum_categoricalSMatrix_mul_conj_col.{w} T₁ T₂
  simp only [hne, ↓reduceIte] at horth
  have h1 := sum_categoricalSMatrix_mul_conj_col.{w} T₁ T₁
  simp only [↓reduceIte] at h1
  have hd1 := leftDimChar_simple_ne_zero.{w} T₁
  have hd2 := leftDimChar_simple_ne_zero.{w} T₂
  have hrel : ∑ X : SimpleClasses C,
        categoricalSMatrix ℂ C X T₁ * conj (categoricalSMatrix ℂ C X T₂) =
      (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T₂.repr) /
        SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T₁.repr)) *
        ∑ X : SimpleClasses C,
          categoricalSMatrix ℂ C X T₁ * conj (categoricalSMatrix ℂ C X T₁) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hx : categoricalSMatrix ℂ C X T₂ =
        (SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T₂.repr) /
          SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T₁.repr)) * categoricalSMatrix ℂ C X T₁ := by
      have hc := hcol X
      field_simp [hd1, hd2] at hc ⊢
      linear_combination hc.symm
    rw [hx, map_mul, map_div₀, leftDimChar_conj_self, leftDimChar_conj_self]
    ring
  rw [horth, h1] at hrel
  have hfp : (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  exact mul_ne_zero (div_ne_zero hd2 hd1) hfp hrel.symm

variable (C) in
/-- Surjectivity of `sMatrixChar` onto ring homomorphisms `SplitK0 C →+* ℂ` for a complex
pseudo-unitary modular category. -/
theorem sMatrixChar_surjective [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    Function.Surjective (sMatrixChar.{w} (C := C)) := by
  classical
  intro ψ
  let c (T : SimpleClasses C) : ℂ :=
    ∑ X : SimpleClasses C, ψ (SplitK0.simpleBasis C X) * conj (categoricalSMatrix ℂ C X T)
  have hsum_c : ∑ T : SimpleClasses C,
      c T * categoricalSMatrix ℂ C (SimpleClasses.classOf (𝟙_ C)) T =
      (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) := by
    calc ∑ T : SimpleClasses C, c T * categoricalSMatrix ℂ C (SimpleClasses.classOf (𝟙_ C)) T
        = ∑ X : SimpleClasses C, ψ (SplitK0.simpleBasis C X) *
            ∑ T : SimpleClasses C,
              categoricalSMatrix ℂ C (SimpleClasses.classOf (𝟙_ C)) T *
                conj (categoricalSMatrix ℂ C X T) := by
            simp_rw [c, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun T _ ↦ by ring
      _ = ψ (SplitK0.simpleBasis C (SimpleClasses.classOf (𝟙_ C))) *
            (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) := by
            simp_rw [sum_categoricalSMatrix_mul_conj_row.{w}]
            rw [Finset.sum_eq_single (SimpleClasses.classOf (𝟙_ C))]
            · simp
            · intro X _ hX; simp [Ne.symm hX]
            · intro h; exact (h (Finset.mem_univ _)).elim
      _ = (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) := by
            rw [← SplitK0.one_eq_simpleBasis, map_one, one_mul]
  have hfp : (frobeniusPerronGlobalDim.{w} ℂ C : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  obtain ⟨T, -, hcT⟩ : ∃ T ∈ Finset.univ, c T ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero fun T hT ↦ by rw [hall T hT, zero_mul]] at hsum_c
    exact hfp hsum_c.symm
  refine ⟨T, ?_⟩
  have hbasis (A : SimpleClasses C) :
      sMatrixChar.{w} T (SplitK0.simpleBasis C A) = ψ (SplitK0.simpleBasis C A) := by
    refine mul_right_cancel₀ hcT ?_
    have hdT := leftDimChar_simple_ne_zero.{w} T
    calc sMatrixChar.{w} T (SplitK0.simpleBasis C A) * c T
        = ∑ X : SimpleClasses C, ψ (SplitK0.simpleBasis C X) *
            ((categoricalSMatrix ℂ C A T * categoricalSMatrix ℂ C X.dual T) /
              SplitK0.leftDimChar.{w} ℂ C (SplitK0.of T.repr)) := by
            rw [sMatrixChar_simpleBasis, Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [categoricalSMatrix_dual_left.{w}]; ring
      _ = ∑ X : SimpleClasses C, ψ (SplitK0.simpleBasis C X) *
            ∑ M : SimpleClasses C,
              (fusionCoeff ℂ A X.dual M : ℂ) * categoricalSMatrix ℂ C M T := by
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [sMatrix_mul_eq_sum_fusionCoeff.{w} A X.dual T, mul_div_cancel_left₀ _ hdT]
      _ = ∑ M : SimpleClasses C, conj (categoricalSMatrix ℂ C M T) *
            ∑ X : SimpleClasses C,
              (fusionCoeff ℂ A M X : ℂ) * ψ (SplitK0.simpleBasis C X) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            let dualEquiv : SimpleClasses C ≃ SimpleClasses C :=
              ⟨SimpleClasses.dual, SimpleClasses.dual,
                SimpleClasses.dual_dual, SimpleClasses.dual_dual⟩
            refine Fintype.sum_equiv dualEquiv _ _ fun M ↦ ?_
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            have hf : fusionCoeff ℂ A X.dual M = fusionCoeff ℂ A M.dual X := by
              rw [fusionCoeff_comm A X.dual M, fusionCoeff_dual_left ℂ X A M,
                fusionCoeff_comm X M A, ← fusionCoeff_dual_left ℂ M A X,
                fusionCoeff_comm M.dual A X]
            rw [hf, ← categoricalSMatrix_dual_left.{w}]
            dsimp only [dualEquiv, Equiv.coe_fn_mk]
            rw [SimpleClasses.dual_dual]
            ring
      _ = ψ (SplitK0.simpleBasis C A) * c T := by
            have hmul (M : SimpleClasses C) :
                ∑ X : SimpleClasses C,
                  (fusionCoeff ℂ A M X : ℂ) * ψ (SplitK0.simpleBasis C X) =
                ψ (SplitK0.simpleBasis C A) * ψ (SplitK0.simpleBasis C M) := by
              have h := congrArg ψ (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff ℂ A M)
              simpa only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast] using
                h.symm
            simp_rw [hmul, c, Finset.mul_sum]
            exact Finset.sum_congr rfl fun M _ ↦ by ring
  have hlin : (sMatrixChar.{w} T).toIntLinearMap = ψ.toIntLinearMap :=
    (SplitK0.simpleBasis C).ext hbasis
  exact RingHom.ext fun x ↦ LinearMap.congr_fun hlin x

variable (C) in
/-- **Character completeness of the categorical $S$-matrix**: in a complex pseudo-unitary modular
category `C`, `T ↦ sMatrixChar T` is a bijection between `SimpleClasses C` and all ring
homomorphisms `SplitK0 C →+* ℂ`. -/
def sMatrixCharEquiv [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    SimpleClasses C ≃ (SplitK0.{w} C →+* ℂ) :=
  Equiv.ofBijective (sMatrixChar.{w} (C := C))
    ⟨sMatrixChar_injective.{w} C, sMatrixChar_surjective.{w} C⟩

/-- Evaluation of `sMatrixCharEquiv` at `T` is `sMatrixChar T`. -/
@[simp]
theorem sMatrixCharEquiv_apply (T : SimpleClasses C)
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    sMatrixCharEquiv.{w} C T = sMatrixChar.{w} T := by rfl

end FiniteSimpleClasses

end SMatrixCharacters

end CategoryTheory
