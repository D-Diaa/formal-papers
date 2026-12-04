module

public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.CategoryTheory.Monoidal.Grading.Universal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
public import TauCeti.CategoryTheory.Semisimple.Equivalence

import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Functor
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Balanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Semisimple.Monoidal

/-!
# Pivotal Functor Preservation and Equivalence Invariance of Modular Invariants

Pivotal preservation for fusion-subcategory inclusions, external tensor box functors, matrix
envelope lifts, and Deligne tensor product functors, together with equivalence invariance of
categorical Hopf links, $S$-matrices, modularity, pseudo-unitarity, Frobenius–Perron dimensions,
pointed subcategories, and universal grading groups.

## Main declarations

* `CategoryTheory.isPivotal_objectProperty_ι`,
  `CategoryTheory.isPivotal_externalBoxTensorFunctor`, `CategoryTheory.isPivotal_matLift`,
  `CategoryTheory.isPivotal_deligneTensorFunctor`.
* `CategoryTheory.hopfLink_map`, `CategoryTheory.endAlgEquivOfSimple_hopfLink_map`,
  `CategoryTheory.categoricalSMatrix_equiv`,
  `CategoryTheory.isModularCategory_iff_of_equivalence`,
  `CategoryTheory.isModularCategory_of_braided_equiv`,
  `CategoryTheory.isPseudoUnitary_iff_of_equivalence`.
* `CategoryTheory.frobeniusPerronDim_map_of_monoidal`,
  `CategoryTheory.simpleClasses_dim_eq_of_equivalence`,
  `CategoryTheory.frobeniusPerronGlobalDim_eq_of_monoidal_equivalence`,
  `CategoryTheory.invertibleSimpleClassesMulEquivOfMonoidalEquiv`,
  `CategoryTheory.invertibleSimpleClassesMulEquivOfMonoidalEquiv_coe`,
  `CategoryTheory.frobeniusPerronGlobalDim_pointedSubcat_eq_of_monoidal_equivalence`.
* `CategoryTheory.universalGradingGroupEquivOfMonoidalEquiv`,
  `CategoryTheory.universalGradingGroupEquivOfMonoidalEquiv_degree`,
  `CategoryTheory.natCard_universalGradingGroup_eq_of_monoidal_equivalence`.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti

universe w w' w₁ w₂ v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Pivotal Preservation for Inclusions, External Tensor Boxes, and Deligne Functors -/

section PivotalPreservation

/-- The inclusion functor `P.ι : P.FullSubcategory ⥤ C` of any fusion subcategory of a pivotal
category is pivotal with respect to the inherited pivotal structure. -/
theorem isPivotal_objectProperty_ι {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [PivotalCategory C] (P : ObjectProperty C) [IsFusionSubcategory P] :
    let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
    P.ι.IsPivotal := by
  let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
  refine Functor.IsPivotal.mk' fun X ↦ ?_
  have hδ (Y : P.FullSubcategory) : (P.ι.mapRightDualIso Y).hom = 𝟙 ((P.ι.obj Y)ᘁ) := by
    refine ExactPairing.rightHom_ext (X := P.ι.obj Y) ?_
    have hη : Functor.OplaxMonoidal.η P.ι = 𝟙 (𝟙_ C) := rfl
    have h1 := P.ι.mapRightDualIso_hom_whiskerRight_evaluation Y
    rw [ObjectProperty.ι_μ, hη, Category.id_comp, ObjectProperty.ι_map,
      ObjectProperty.exactPairingFullSubcategory_evaluation_hom] at h1
    exact (h1.trans (Category.comp_id _)).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm))
  have hφ : P.ι.map (pivotalIsoApp X).hom = (pivotalIsoApp (P.ι.obj X)).hom := by
    rw [ObjectProperty.ι_map, ← pivotalIso_hom_app]; rfl
  have hmate : ((P.ι.mapRightDualIso X).hom)ᘁ = 𝟙 (((P.ι.obj X)ᘁ)ᘁ) :=
    (congrArg rightAdjointMate (hδ X)).trans rightAdjointMate_id
  rw [hφ, hδ Xᘁ, hmate]
  exact (Category.comp_id _).trans (Category.comp_id _).symm

section ExternalBoxPivotal

private lemma externalBoxTensor_drinfeldIso_hom {k : Type w} [CommRing k]
    {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] [Linear k D₁] [MonoidalCategory D₁]
    [MonoidalPreadditive D₁] [MonoidalLinear k D₁] [BraidedCategory D₁] [RigidCategory D₁]
    {D₂ : Type u₂} [Category.{v₂} D₂] [Preadditive D₂] [Linear k D₂] [MonoidalCategory D₂]
    [MonoidalPreadditive D₂] [MonoidalLinear k D₂] [BraidedCategory D₂] [RigidCategory D₂]
    (X : ExternalTensorBox k D₁ D₂) :
    (drinfeldIso X).hom =
      ExternalTensorBox.homMk (k := k) (X := X) (Y := ((Xᘁ : ExternalTensorBox k D₁ D₂)ᘁ))
        (drinfeldIso X.fst).hom (drinfeldIso X.snd).hom := by
  refine ExactPairing.rightHom_ext (X := Xᘁ) ?_
  rw [drinfeldIso_hom_comp_evaluation]
  simp only [ExternalTensorBox.braiding_hom, ExternalTensorBox.evaluation_rightDual,
    ExternalTensorBox.whiskerRight_tmul, ExternalTensorBox.tmul_comp_tmul,
    ExternalTensorBox.rightDual_fst, ExternalTensorBox.rightDual_snd,
    drinfeldIso_hom_comp_evaluation]

private lemma externalBoxTensor_drinfeldIso_inv {k : Type w} [CommRing k]
    {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] [Linear k D₁] [MonoidalCategory D₁]
    [MonoidalPreadditive D₁] [MonoidalLinear k D₁] [BraidedCategory D₁] [RigidCategory D₁]
    {D₂ : Type u₂} [Category.{v₂} D₂] [Preadditive D₂] [Linear k D₂] [MonoidalCategory D₂]
    [MonoidalPreadditive D₂] [MonoidalLinear k D₂] [BraidedCategory D₂] [RigidCategory D₂]
    (X : ExternalTensorBox k D₁ D₂) :
    (drinfeldIso X).inv =
      ExternalTensorBox.homMk (k := k) (X := ((Xᘁ : ExternalTensorBox k D₁ D₂)ᘁ)) (Y := X)
        (drinfeldIso X.fst).inv (drinfeldIso X.snd).inv := by
  apply Iso.inv_ext
  rw [externalBoxTensor_drinfeldIso_hom, ExternalTensorBox.tmul_comp_tmul, Iso.hom_inv_id,
    Iso.hom_inv_id]; rfl

/-- The bilinear tensor functor `externalBoxTensorFunctor F₁ F₂` is pivotal when `F₁` and `F₂`
are braided pivotal functors whose images braided-centralize each other. -/
theorem isPivotal_externalBoxTensorFunctor {k : Type w} [CommRing k]
    {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] [Linear k D₁] [MonoidalCategory D₁]
    [MonoidalPreadditive D₁] [MonoidalLinear k D₁] [BraidedCategory D₁] [RigidCategory D₁]
    [PivotalCategory D₁]
    {D₂ : Type u₂} [Category.{v₂} D₂] [Preadditive D₂] [Linear k D₂] [MonoidalCategory D₂]
    [MonoidalPreadditive D₂] [MonoidalLinear k D₂] [BraidedCategory D₂] [RigidCategory D₂]
    [PivotalCategory D₂]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear k E] [BraidedCategory E] [RigidCategory E]
    [PivotalCategory E] (F₁ : D₁ ⥤ E) (F₂ : D₂ ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Braided] [F₂.Braided] [F₁.IsPivotal] [F₂.IsPivotal]
    (hcent : ∀ (X : D₁) (Y : D₂), BraidedCentralizes (F₁.obj X) (F₂.obj Y)) :
    let _ := externalBoxTensorFunctorBraided (k := k) F₁ F₂ hcent
    (externalBoxTensorFunctor (k := k) F₁ F₂).IsPivotal := by
  let _ := externalBoxTensorFunctorBraided (k := k) F₁ F₂ hcent
  let _ := balancedOfBraidedPivotal (ExternalTensorBox k D₁ D₂)
  let _ := balancedOfBraidedPivotal D₁; let _ := balancedOfBraidedPivotal D₂
  let _ := balancedOfBraidedPivotal E
  have _ : F₁.IsBalanced := F₁.isBalanced_iff_isPivotal.mpr inferInstance
  have _ : F₂.IsBalanced := F₂.isBalanced_iff_isPivotal.mpr inferInstance
  refine (externalBoxTensorFunctor (k := k) F₁ F₂).isBalanced_iff_isPivotal.mp ⟨fun X ↦ ?_⟩
  have htw : (balancedOfBraidedPivotal (ExternalTensorBox k D₁ D₂)).twist.hom.app X =
      ExternalTensorBox.homMk (k := k) (X := X) (Y := X)
        ((balancedOfBraidedPivotal D₁).twist.hom.app X.fst)
        ((balancedOfBraidedPivotal D₂).twist.hom.app X.snd) := by
    rw [balancedOfBraidedPivotal_twist_hom_app, ExternalTensorBox.pivotalIsoApp_hom,
      externalBoxTensor_drinfeldIso_inv, ExternalTensorBox.tmul_comp_tmul,
      ← balancedOfBraidedPivotal_twist_hom_app, ← balancedOfBraidedPivotal_twist_hom_app]
  dsimp only [Functor.id_obj]
  change (externalBoxTensorFunctor (k := k) F₁ F₂).map
      ((balancedOfBraidedPivotal (ExternalTensorBox k D₁ D₂)).twist.hom.app X) =
    (balancedOfBraidedPivotal E).twist.hom.app (F₁.obj X.fst ⊗ F₂.obj X.snd)
  rw [htw, externalBoxTensorFunctor_map_tmul, Functor.IsBalanced.map_twist_hom_app,
    Functor.IsBalanced.map_twist_hom_app,
    (balancedOfBraidedPivotal E).twist_tensor (F₁.obj X.fst) (F₂.obj X.snd),
    (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mp
      (hcent X.fst X.snd)]
  dsimp only [Functor.id_obj]
  exact (Category.comp_id _).symm

end ExternalBoxPivotal

/-- If `H : C₀ ⥤ E` is an additive braided pivotal functor into an additive category with finite
biproducts, then `Mat_.lift H : Mat_ C₀ ⥤ E` is pivotal. -/
theorem isPivotal_matLift
    {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀] [MonoidalCategory C₀]
    [MonoidalPreadditive C₀] [BraidedCategory C₀] [RigidCategory C₀] [PivotalCategory C₀]
    {E : Type u₁} [Category.{v₁} E] [Preadditive E] [HasFiniteBiproducts E]
    [MonoidalCategory E] [MonoidalPreadditive E] [BraidedCategory E] [RigidCategory E]
    [PivotalCategory E] (H : C₀ ⥤ E) [H.Additive] [H.Braided] [H.IsPivotal] :
    (Mat_.lift H).IsPivotal := by
  let F := Mat_.lift H
  let _ := balancedOfBraidedPivotal (Mat_ C₀); let _ := balancedOfBraidedPivotal C₀
  let _ := balancedOfBraidedPivotal E
  have _ : H.IsBalanced := H.isBalanced_iff_isPivotal.mpr inferInstance
  refine F.isBalanced_iff_isPivotal.mp ⟨fun M ↦ ?_⟩
  have hsing (X : C₀) :
      F.map ((balancedOfBraidedPivotal (Mat_ C₀)).twist.hom.app ((Mat_.embedding C₀).obj X)) =
        (balancedOfBraidedPivotal E).twist.hom.app (F.obj ((Mat_.embedding C₀).obj X)) := by
    let eX := (Mat_.embeddingLiftIso H).app X
    rw [← Mat_.embedding_map_twist]
    change (Mat_.embedding C₀ ⋙ F).map ((balancedOfBraidedPivotal C₀).twist.hom.app X) = _
    have hnat : (Mat_.embedding C₀ ⋙ F).map ((balancedOfBraidedPivotal C₀).twist.hom.app X) ≫
        eX.hom = eX.hom ≫ H.map ((balancedOfBraidedPivotal C₀).twist.hom.app X) :=
      (Mat_.embeddingLiftIso H).hom.naturality ((balancedOfBraidedPivotal C₀).twist.hom.app X)
    have hnatE := (balancedOfBraidedPivotal E).twist.hom.naturality eX.hom
    change eX.hom ≫ (balancedOfBraidedPivotal E).twist.hom.app (H.obj X) =
      (balancedOfBraidedPivotal E).twist.hom.app (F.obj ((Mat_.embedding C₀).obj X)) ≫ eX.hom
      at hnatE
    rw [(Iso.eq_comp_inv eX).mpr hnat, Functor.IsBalanced.map_twist_hom_app, hnatE,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let fM : M.ι → Mat_ C₀ := fun j ↦ (Mat_.embedding C₀).obj (M.X j)
  let e := Mat_.isoBiproductEmbedding M
  let p (i : M.ι) : M ⟶ fM i := e.hom ≫ biproduct.π fM i
  let q (i : M.ι) : fM i ⟶ M := biproduct.ι fM i ≫ e.inv
  have htot : ∑ i : M.ι, p i ≫ q i = 𝟙 M := calc
    ∑ i : M.ι, p i ≫ q i = e.hom ≫ (∑ i : M.ι, biproduct.π fM i ≫ biproduct.ι fM i) ≫ e.inv := by
      simp only [p, q, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 M := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]
  calc F.map ((balancedOfBraidedPivotal (Mat_ C₀)).twist.hom.app M)
      = F.map ((∑ i : M.ι, p i ≫ q i) ≫
          (balancedOfBraidedPivotal (Mat_ C₀)).twist.hom.app M) := by rw [htot, Category.id_comp]
    _ = ∑ i : M.ι, F.map (p i) ≫
          F.map (q i ≫ (balancedOfBraidedPivotal (Mat_ C₀)).twist.hom.app M) := by
          simp only [Preadditive.sum_comp, Functor.map_sum, Category.assoc, Functor.map_comp]
    _ = ∑ i : M.ι, F.map (p i) ≫
          F.map ((balancedOfBraidedPivotal (Mat_ C₀)).twist.hom.app (fM i)) ≫ F.map (q i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hnat := (balancedOfBraidedPivotal (Mat_ C₀)).twist.hom.naturality (q i)
            dsimp only [Functor.id_map, Functor.id_obj] at hnat
            rw [hnat]; congr 1; exact F.map_comp _ _
    _ = ∑ i : M.ι, F.map (p i) ≫
          (balancedOfBraidedPivotal E).twist.hom.app (F.obj (fM i)) ≫ F.map (q i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hsing (M.X i)]
    _ = ∑ i : M.ι, (F.map (p i) ≫ F.map (q i)) ≫
          (balancedOfBraidedPivotal E).twist.hom.app (F.obj M) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hnat := (balancedOfBraidedPivotal E).twist.hom.naturality (F.map (q i))
            dsimp only [Functor.id_map, Functor.id_obj] at hnat
            rw [← hnat, Category.assoc]
    _ = (balancedOfBraidedPivotal E).twist.hom.app (F.obj M) := by
          rw [← Preadditive.sum_comp]; simp only [← Functor.map_comp, ← Functor.map_sum, htot,
            Functor.map_id, Category.id_comp]

/-- `deligneTensorFunctor k F₁ F₂` is pivotal when `F₁` and `F₂` are braided pivotal functors
whose images braided-centralize each other. -/
theorem isPivotal_deligneTensorFunctor {k : Type w} [CommRing k]
    {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] [Linear k D₁] [MonoidalCategory D₁]
    [MonoidalPreadditive D₁] [MonoidalLinear k D₁] [BraidedCategory D₁] [RigidCategory D₁]
    [PivotalCategory D₁]
    {D₂ : Type u₁} [Category.{v₁} D₂] [Preadditive D₂] [Linear k D₂] [MonoidalCategory D₂]
    [MonoidalPreadditive D₂] [MonoidalLinear k D₂] [BraidedCategory D₂] [RigidCategory D₂]
    [PivotalCategory D₂]
    {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
    [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] [BraidedCategory E]
    [RigidCategory E] [PivotalCategory E] (F₁ : D₁ ⥤ E) (F₂ : D₂ ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Braided] [F₂.Braided] [F₁.IsPivotal] [F₂.IsPivotal]
    (hcent : ∀ (X : D₁) (Y : D₂), BraidedCentralizes (F₁.obj X) (F₂.obj Y)) :
    let _ := deligneTensorFunctorBraided (k := k) F₁ F₂ hcent
    (deligneTensorFunctor (k := k) F₁ F₂).IsPivotal := by
  let _ := externalBoxTensorFunctorBraided (k := k) F₁ F₂ hcent
  have _ : (externalBoxTensorFunctor (k := k) F₁ F₂).IsPivotal :=
    isPivotal_externalBoxTensorFunctor F₁ F₂ hcent
  exact isPivotal_matLift (externalBoxTensorFunctor (k := k) F₁ F₂)

end PivotalPreservation

/-! ### 2. Equivalence Invariance of Modularity, Dimensions, and Grading -/

section EquivalenceInvariance

section BraidedPivotalEquiv

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [RigidCategory D] [PivotalCategory D] [SphericalCategory D]
variable {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] [BraidedCategory E]
  [RigidCategory E] [PivotalCategory E] [SphericalCategory E]

/-- A braided pivotal functor preserves categorical Hopf links up to the unit comparisons. -/
theorem hopfLink_map (F : D ⥤ E) [F.Braided] [F.IsPivotal] (X Y : D) :
    hopfLink (F.obj X) (F.obj Y) =
      Functor.LaxMonoidal.ε F ≫ F.map (hopfLink X Y) ≫ Functor.OplaxMonoidal.η F := by
  rw [hopfLink_def, hopfLink_def]
  let i := Functor.Monoidal.μIso F X Y
  have hconj :
      i.inv ≫ ((β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom) ≫ i.hom =
        F.map ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [Category.assoc, Iso.inv_comp_eq, F.map_comp, ← Category.assoc]
    dsimp only [i]
    rw [Functor.Monoidal.μIso_hom, Category.assoc, ← Functor.LaxBraided.braided,
      ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc]
  rw [← F.trace_map, ← hconj, TauCeti.trace_conj i]

/-- Over an algebraically closed field `k`, a `k`-linear additive braided pivotal functor
preserves scalar Hopf links. -/
theorem endAlgEquivOfSimple_hopfLink_map (k : Type w') [Field k] [IsAlgClosed k]
    [Preadditive D] [Linear k D] [HasKernels D] [Simple (𝟙_ D)] [FiniteDimensional k (𝟙_ D ⟶ 𝟙_ D)]
    [Preadditive E] [Linear k E] [HasKernels E] [Simple (𝟙_ E)] [FiniteDimensional k (𝟙_ E ⟶ 𝟙_ E)]
    (F : D ⥤ E) [Functor.Linear k F] [F.Braided] [F.IsPivotal] (X Y : D) :
    endAlgEquivOfSimple k (𝟙_ E) (End.of (hopfLink (F.obj X) (F.obj Y))) =
      endAlgEquivOfSimple k (𝟙_ D) (End.of (hopfLink X Y)) := by
  let a : k := endAlgEquivOfSimple k (𝟙_ D) (End.of (hopfLink X Y))
  have ha : hopfLink X Y = a • 𝟙 (𝟙_ D) :=
    (endAlgEquivOfSimple_smul_id (k := k) (C := D) (End.of (hopfLink X Y))).symm
  refine (endAlgEquivOfSimple_apply_eq_iff (k := k)
    (End.of (hopfLink (F.obj X) (F.obj Y))) a).mpr ?_
  rw [hopfLink_map, ha, F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Functor.Monoidal.ε_η]

/-- Categorical $S$-matrix entries are invariant under `k`-linear additive braided pivotal
equivalences. -/
theorem categoricalSMatrix_equiv (k : Type w') [Field k] [IsAlgClosed k]
    [Preadditive D] [Linear k D] [HasKernels D] [Simple (𝟙_ D)]
    [FiniteDimensional k (𝟙_ D ⟶ 𝟙_ D)]
    [Preadditive E] [Linear k E] [HasKernels E] [Simple (𝟙_ E)]
    [FiniteDimensional k (𝟙_ E ⟶ 𝟙_ E)]
    (e : D ≌ E) [Functor.Linear k e.functor]
    [e.functor.Braided] [e.functor.IsPivotal] (S T : SimpleClasses D) :
    categoricalSMatrix k E (SimpleClasses.equiv e S) (SimpleClasses.equiv e T) =
      categoricalSMatrix k D S T := by
  rw [categoricalSMatrix_apply, categoricalSMatrix_apply,
    hopfLink_eq_of_iso (SimpleClasses.equivApplyReprIso e S)
      (SimpleClasses.equivApplyReprIso e T),
    endAlgEquivOfSimple_hopfLink_map k e.functor S.repr T.repr]

/-- `IsModularCategory k` is invariant under `k`-linear additive braided pivotal equivalences. -/
theorem isModularCategory_iff_of_equivalence (k : Type w') [Field k] [IsAlgClosed k]
    [Preadditive D] [Linear k D] [HasKernels D] [Simple (𝟙_ D)]
    [FiniteDimensional k (𝟙_ D ⟶ 𝟙_ D)] [Fintype (SimpleClasses D)]
    [Preadditive E] [Linear k E] [HasKernels E] [Simple (𝟙_ E)]
    [FiniteDimensional k (𝟙_ E ⟶ 𝟙_ E)] [Fintype (SimpleClasses E)]
    (e : D ≌ E) [Functor.Linear k e.functor]
    [e.functor.Braided] [e.functor.IsPivotal] :
    IsModularCategory k D ↔ IsModularCategory k E := by
  classical
  let φ := SimpleClasses.equiv e
  have hmat : categoricalSMatrix k D = Matrix.reindex φ.symm φ.symm (categoricalSMatrix k E) := by
    ext S T
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, φ, Equiv.symm_symm]
    exact (categoricalSMatrix_equiv k e S T).symm
  rw [isModularCategory_iff, isModularCategory_iff, hmat, Matrix.det_reindex_self]

/-- Forward transport of `IsModularCategory k` across a `k`-linear additive braided pivotal
equivalence. -/
theorem isModularCategory_of_braided_equiv (k : Type w') [Field k] [IsAlgClosed k]
    [Preadditive D] [Linear k D] [HasKernels D] [Simple (𝟙_ D)]
    [FiniteDimensional k (𝟙_ D ⟶ 𝟙_ D)] [Fintype (SimpleClasses D)]
    [Preadditive E] [Linear k E] [HasKernels E] [Simple (𝟙_ E)]
    [FiniteDimensional k (𝟙_ E ⟶ 𝟙_ E)] [Fintype (SimpleClasses E)]
    (e : D ≌ E) [Functor.Linear k e.functor]
    [e.functor.Braided] [e.functor.IsPivotal] [IsModularCategory k D] :
    IsModularCategory k E :=
  (isModularCategory_iff_of_equivalence k e).mp inferInstance

end BraidedPivotalEquiv

section PseudoUnitaryEquiv

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [PivotalCategory D]
  [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{w₁} D] [Fintype (SimpleClasses D)]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [PivotalCategory E]
  [IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ E)]
  [EssentiallySmall.{w₂} E] [Fintype (SimpleClasses E)]

/-- Pseudo-unitarity of complex pivotal fusion categories is invariant under `ℂ`-linear additive
monoidal pivotal equivalences. -/
theorem isPseudoUnitary_iff_of_equivalence
    (e : D ≌ E) [e.functor.Additive] [Functor.Linear ℂ e.functor]
    [e.functor.Monoidal] [e.functor.IsPivotal] :
    IsPseudoUnitary.{w₁} D ↔ IsPseudoUnitary.{w₂} E := by
  have hld (X : D) :
      endAlgEquivOfSimple ℂ (𝟙_ E) (End.of (leftDim (e.functor.obj X))) =
        endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (leftDim X)) := by
    let a : ℂ := endAlgEquivOfSimple ℂ (𝟙_ D) (End.of (leftDim X))
    have ha : leftDim X = a • 𝟙 (𝟙_ D) :=
      (endAlgEquivOfSimple_smul_id (k := ℂ) (C := D) (End.of (leftDim X))).symm
    refine (endAlgEquivOfSimple_apply_eq_iff (k := ℂ)
      (End.of (leftDim (e.functor.obj X))) a).mpr ?_
    rw [e.functor.leftDim_map X, ha, e.functor.map_smul, e.functor.map_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  have hfp (X : D) :
      frobeniusPerronDim.{w₂} ℂ (e.functor.obj X) = frobeniusPerronDim.{w₁} ℂ X := by
    let χ : SplitK0.{w₁} D →+* ℝ :=
      (SplitK0.frobeniusPerronChar.{w₂} ℂ E).comp (SplitK0.mapRingHom e.functor)
    have hχ : χ = SplitK0.frobeniusPerronChar.{w₁} ℂ D :=
      SplitK0.eq_frobeniusPerronChar.{w₁} ℂ fun S ↦ by
        simpa only [χ, RingHom.comp_apply, SplitK0.simpleBasis_apply, SplitK0.mapRingHom_of,
          SplitK0.frobeniusPerronChar_of] using
          frobeniusPerronDim_nonneg.{w₂} ℂ (e.functor.obj S.repr)
    simpa only [χ, RingHom.comp_apply, SplitK0.mapRingHom_of,
      SplitK0.frobeniusPerronChar_of] using DFunLike.congr_fun hχ (SplitK0.of X)
  rw [isPseudoUnitary_iff_norm_leftDim_eq, isPseudoUnitary_iff_norm_leftDim_eq]
  refine ⟨fun hD Y _ ↦ ?_, fun hE X _ ↦ ?_⟩
  · have _ : Simple (e.inverse.obj Y) := CategoryTheory.simple_obj e.inverse Y
    have hiso : e.functor.obj (e.inverse.obj Y) ≅ Y := e.counitIso.app Y
    rw [← leftDim_congr hiso, ← frobeniusPerronDim_eq_of_iso ℂ hiso, hld _, hfp _]; exact hD _
  · have _ : Simple (e.functor.obj X) := CategoryTheory.simple_obj e.functor X
    rw [← hld X, ← hfp X]; exact hE (e.functor.obj X)

end PseudoUnitaryEquiv

section MonoidalEquiv

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [RigidCategory D] [IsFiniteSemisimpleCategory D] [Simple (𝟙_ D)]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E] [MonoidalCategory E] [MonoidalPreadditive E]
  [RigidCategory E] [IsFiniteSemisimpleCategory E] [Simple (𝟙_ E)]

/-- An additive strong monoidal functor `F : D ⥤ E` preserves Frobenius–Perron dimensions. -/
theorem frobeniusPerronDim_map_of_monoidal (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₁} D] [Finite (SimpleClasses D)]
    [Linear k E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₂} E] [Finite (SimpleClasses E)]
    (F : D ⥤ E) [F.Additive] [F.Monoidal] (X : D) :
    frobeniusPerronDim.{w₂} k (F.obj X) = frobeniusPerronDim.{w₁} k X := by
  let χ : SplitK0.{w₁} D →+* ℝ :=
    (SplitK0.frobeniusPerronChar.{w₂} k E).comp (SplitK0.mapRingHom F)
  have hχ : χ = SplitK0.frobeniusPerronChar.{w₁} k D :=
    SplitK0.eq_frobeniusPerronChar.{w₁} k fun S ↦ by
      simpa only [χ, RingHom.comp_apply, SplitK0.simpleBasis_apply, SplitK0.mapRingHom_of,
        SplitK0.frobeniusPerronChar_of] using frobeniusPerronDim_nonneg.{w₂} k (F.obj S.repr)
  simpa only [χ, RingHom.comp_apply, SplitK0.mapRingHom_of,
    SplitK0.frobeniusPerronChar_of] using DFunLike.congr_fun hχ (SplitK0.of X)

/-- Under a monoidal equivalence `e : D ≌ E`, corresponding simple classes have equal
Frobenius–Perron dimensions. -/
theorem simpleClasses_dim_eq_of_equivalence (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₁} D] [Finite (SimpleClasses D)]
    [Linear k E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₂} E] [Finite (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal] (S : SimpleClasses D) :
    frobeniusPerronDim.{w₂} k (SimpleClasses.equiv e S).repr = frobeniusPerronDim.{w₁} k S.repr :=
  (frobeniusPerronDim_eq_of_iso k (SimpleClasses.equivApplyReprIso e S)).trans
    (frobeniusPerronDim_map_of_monoidal k e.functor S.repr)

/-- Global Frobenius–Perron dimensions are invariant under monoidal equivalences. -/
theorem frobeniusPerronGlobalDim_eq_of_monoidal_equivalence (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₁} D] [Fintype (SimpleClasses D)]
    [Linear k E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₂} E] [Fintype (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal] :
    frobeniusPerronGlobalDim.{w₁} k D = frobeniusPerronGlobalDim.{w₂} k E := by
  rw [frobeniusPerronGlobalDim_def, frobeniusPerronGlobalDim_def,
    ← Equiv.sum_comp (SimpleClasses.equiv e)]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [simpleClasses_dim_eq_of_equivalence k e S]

/-- A monoidal equivalence `e : D ≌ E` induces a group isomorphism between the groups of
invertible simple classes `InvertibleSimpleClasses k D ≃* InvertibleSimpleClasses k E`. -/
def invertibleSimpleClassesMulEquivOfMonoidalEquiv (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k D] [MonoidalLinear k D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₁} D] [Finite (SimpleClasses D)]
    [Linear k E] [MonoidalLinear k E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₂} E] [Finite (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal] :
    InvertibleSimpleClasses.{w₁} k D ≃* InvertibleSimpleClasses.{w₂} k E where
  toFun g := ⟨SimpleClasses.equiv e g.1, by
    rw [isInvertibleSimpleClass_iff, simpleClasses_dim_eq_of_equivalence k e g.1]; exact g.2⟩
  invFun h := ⟨(SimpleClasses.equiv e).symm h.1, by
    rw [isInvertibleSimpleClass_iff, ← simpleClasses_dim_eq_of_equivalence k e,
      Equiv.apply_symm_apply]; exact h.2⟩
  left_inv g := Subtype.ext ((SimpleClasses.equiv e).left_inv g.1)
  right_inv h := Subtype.ext ((SimpleClasses.equiv e).right_inv h.1)
  map_mul' g h := Subtype.ext <| (SimpleClasses.eq_iff_nonempty_iso _ _).mpr <| by
    have hg : IsInvertibleSimpleClass.{w₂} k (SimpleClasses.equiv e g.1) := by
      rw [isInvertibleSimpleClass_iff, simpleClasses_dim_eq_of_equivalence k e g.1]; exact g.2
    have hh : IsInvertibleSimpleClass.{w₂} k (SimpleClasses.equiv e h.1) := by
      rw [isInvertibleSimpleClass_iff, simpleClasses_dim_eq_of_equivalence k e h.1]; exact h.2
    exact ⟨SimpleClasses.equivApplyReprIso e (g * h).1 ≪≫
      e.functor.mapIso (invertibleSimpleClassesMulReprIso k g h) ≪≫
      (Functor.Monoidal.μIso e.functor g.1.repr h.1.repr).symm ≪≫
      tensorIso (SimpleClasses.equivApplyReprIso e g.1).symm
        (SimpleClasses.equivApplyReprIso e h.1).symm ≪≫
      (invertibleSimpleClassesMulReprIso k ⟨_, hg⟩ ⟨_, hh⟩).symm⟩

/-- Underlying simple class of `invertibleSimpleClassesMulEquivOfMonoidalEquiv`. -/
@[simp]
theorem invertibleSimpleClassesMulEquivOfMonoidalEquiv_coe
    (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k D] [MonoidalLinear k D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₁} D] [Finite (SimpleClasses D)]
    [Linear k E] [MonoidalLinear k E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₂} E] [Finite (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal]
    (g : InvertibleSimpleClasses.{w₁} k D) :
    (invertibleSimpleClassesMulEquivOfMonoidalEquiv k e g).1 =
      SimpleClasses.equiv e g.1 := by rfl

/-- The global Frobenius–Perron dimension of the pointed subcategory is invariant under monoidal
equivalences. -/
theorem frobeniusPerronGlobalDim_pointedSubcat_eq_of_monoidal_equivalence
    (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k D] [MonoidalLinear k D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₁} D] [Fintype (SimpleClasses D)]
    [Linear k E] [MonoidalLinear k E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w₂} E] [Fintype (SimpleClasses E)]
    (e : D ≌ E) [e.functor.Additive] [e.functor.Monoidal] :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w₁} k D)
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w₂} k E)
    frobeniusPerronGlobalDim.{w₁} k (pointedSubcatProp.{w₁} k D).FullSubcategory =
      frobeniusPerronGlobalDim.{w₂} k (pointedSubcatProp.{w₂} k E).FullSubcategory := by
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w₁} k D)
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w₂} k E)
  dsimp only
  rw [frobeniusPerronGlobalDim_pointedSubcat k, frobeniusPerronGlobalDim_pointedSubcat k]
  exact congrArg (Nat.cast : ℕ → ℝ)
    (Nat.card_congr (invertibleSimpleClassesMulEquivOfMonoidalEquiv k e).toEquiv)

end MonoidalEquiv

section UniversalGradingEquiv

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [MonoidalCategory D]
variable {E : Type u₂} [Category.{v₂} E] [Abelian E] [MonoidalCategory E]

/-- A strong monoidal equivalence `e : D ≌ E` induces a group isomorphism
`universalGradingGroup D ≃* universalGradingGroup E`. -/
def universalGradingGroupEquivOfMonoidalEquiv (e : D ≌ E) [e.functor.Monoidal] :
    universalGradingGroup D ≃* universalGradingGroup E :=
  let φ := SimpleClasses.equiv e
  let toFun : universalGradingGroup D →* universalGradingGroup E :=
    universalGradingGroup.lift (fun S ↦ universalGradingGroup.degree (φ S)) fun S T U f hf ↦ by
      have hf' : e.functor.map f ≠ 0 :=
        fun h0 ↦ hf (e.functor.map_injective (by rw [h0, e.functor.map_zero]))
      let g : (φ U).repr ⟶ (φ S).repr ⊗ (φ T).repr :=
        (SimpleClasses.equivApplyReprIso e U).hom ≫ e.functor.map f ≫
          Functor.OplaxMonoidal.δ e.functor S.repr T.repr ≫
          ((SimpleClasses.equivApplyReprIso e S).inv ⊗ₘ (SimpleClasses.equivApplyReprIso e T).inv)
      have hg : g ≠ 0 := fun h0 ↦ hf' <| by
        have h1 := congrArg (fun m ↦ (SimpleClasses.equivApplyReprIso e U).inv ≫ m ≫
          ((SimpleClasses.equivApplyReprIso e S).hom ⊗ₘ (SimpleClasses.equivApplyReprIso e T).hom) ≫
          Functor.LaxMonoidal.μ e.functor S.repr T.repr) h0
        simpa only [g, Category.assoc, Iso.inv_hom_id_assoc, comp_zero, zero_comp,
          Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
          Category.id_comp, Functor.Monoidal.δ_μ, Category.comp_id] using h1
      exact universalGradingGroup.degree_mul (φ S) (φ T) (φ U) g hg
  let invFun : universalGradingGroup E →* universalGradingGroup D :=
    universalGradingGroup.lift (fun S' ↦ universalGradingGroup.degree (φ.symm S'))
      fun S' T' U' f hf ↦ by
        let S := φ.symm S'; let T := φ.symm T'; let U := φ.symm U'
        let eU : e.functor.obj U.repr ≅ U'.repr := (SimpleClasses.equivApplyReprIso e U).symm ≪≫
          eqToIso (congrArg SimpleClasses.repr (φ.apply_symm_apply U'))
        let eS : S'.repr ≅ e.functor.obj S.repr :=
          eqToIso (congrArg SimpleClasses.repr (φ.apply_symm_apply S').symm) ≪≫
            SimpleClasses.equivApplyReprIso e S
        let eT : T'.repr ≅ e.functor.obj T.repr :=
          eqToIso (congrArg SimpleClasses.repr (φ.apply_symm_apply T').symm) ≪≫
            SimpleClasses.equivApplyReprIso e T
        let g : e.functor.obj U.repr ⟶ e.functor.obj (S.repr ⊗ T.repr) :=
          eU.hom ≫ f ≫ (eS.hom ⊗ₘ eT.hom) ≫ Functor.LaxMonoidal.μ e.functor S.repr T.repr
        obtain ⟨h, hh⟩ := e.functor.map_surjective g
        have hne : h ≠ 0 := fun h0 ↦ hf <| by
          have hg0 : g = 0 := by rw [← hh, h0, e.functor.map_zero]
          have h1 := congrArg (fun m ↦ eU.inv ≫ m ≫
            Functor.OplaxMonoidal.δ e.functor S.repr T.repr ≫ (eS.inv ⊗ₘ eT.inv)) hg0
          simpa only [g, Category.assoc, Iso.inv_hom_id_assoc, comp_zero, zero_comp,
            Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
            Category.comp_id] using h1
        exact universalGradingGroup.degree_mul S T U h hne
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ DFunLike.congr_fun
      (universalGradingGroup.hom_ext (f := invFun.comp toFun) (g := MonoidHom.id _) fun S ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toFun, invFun,
          universalGradingGroup.lift_degree, Equiv.symm_apply_apply, φ]) x
    right_inv := fun y ↦ DFunLike.congr_fun
      (universalGradingGroup.hom_ext (f := toFun.comp invFun) (g := MonoidHom.id _) fun S' ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toFun, invFun,
          universalGradingGroup.lift_degree, Equiv.apply_symm_apply, φ]) y
    map_mul' := toFun.map_mul }

/-- Degree evaluation of `universalGradingGroupEquivOfMonoidalEquiv`. -/
@[simp]
theorem universalGradingGroupEquivOfMonoidalEquiv_degree
    (e : D ≌ E) [e.functor.Monoidal] (S : SimpleClasses D) :
    universalGradingGroupEquivOfMonoidalEquiv e (universalGradingGroup.degree S) =
      universalGradingGroup.degree (SimpleClasses.equiv e S) := by
  change universalGradingGroup.lift _ _ (universalGradingGroup.degree S) = _
  exact universalGradingGroup.lift_degree _ _ S

/-- The order of the universal grading group is invariant under strong monoidal equivalences. -/
theorem natCard_universalGradingGroup_eq_of_monoidal_equivalence
    (e : D ≌ E) [e.functor.Monoidal] :
    Nat.card (universalGradingGroup D) = Nat.card (universalGradingGroup E) :=
  Nat.card_congr (universalGradingGroupEquivOfMonoidalEquiv e).toEquiv

end UniversalGradingEquiv

end EquivalenceInvariance

end CategoryTheory
