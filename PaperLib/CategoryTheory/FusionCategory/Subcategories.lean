module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Grading.Adjoint
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.Analysis.RCLike.Sum
import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
import TauCeti.CategoryTheory.Semisimple.Monoidal

/-!
# Fusion Subcategories, Universal Grading Dimensions, Nilpotency, and Weak Integrality
Fusion subcategories on `ObjectProperty.FullSubcategory`, invertible simple classes and pointed
subcategories, adjoint subcategories, universal grading dimension factorization, upper central
series and nilpotency, weak integrality, integrality, `p`-fusion categories, and the
Etingof–Nikshych–Ostrik quadratic and adjoint integrality theorems under standard Lean axioms via
finite Galois closures in `ℂ`.

## Main declarations
- `simpleSetObjProp`, `IsFusionSubcategory`, `isFusionSubcategory_iff`,
  `isFusionSubcategory_simpleSetObjProp_iff`, `IsFusionSubcategory.eq_simpleSetObjProp`,
  `simple_iff_simple_obj`, `simpleClassesFullSubcategoryEquiv`, `fullSubcategoryRigidCategory`,
  `fullSubcategoryPivotalCategory`, `fullSubcategorySphericalCategory`,
  `fullSubcategoryBalancedCategory`, `fullSubcategoryRibbonCategory`,
  `frobeniusPerronDim_fullSubcategory_eq`, `frobeniusPerronGlobalDim_fullSubcategory`,
  `leftTrace_fullSubcategory`, `leftDim_fullSubcategory`, `rightTrace_fullSubcategory`,
  `rightDim_fullSubcategory`, `quantumDim_fullSubcategory`.
- `IsInvertibleSimpleClass`, `isInvertibleSimpleClass_iff_nonempty_iso_unit`,
  `InvertibleSimpleClasses`, `pointedSubcatProp`, `pointedSubgroupProp`,
  `frobeniusPerronGlobalDim_pointedSubcat`, `frobeniusPerronGlobalDim_pointedSubgroupProp`,
  `IsPointedFusion`, `IsPerfectFusion`.
- `adjointSubcatProp`, `sum_sq_frobeniusPerronDim_of_degree_eq`,
  `frobeniusPerronGlobalDim_eq_card_universalGradingGroup_mul_adjoint`, `adjointSimpleClosure`,
  `upperCentralSeriesSimpleSet`, `IsNilpotentFusion`, `isNilpotentFusion_fullSubcategory`,
  `isWeaklyIntegral_of_isNilpotentFusion`.
- `IsWeaklyIntegral`, `IsWeaklyIntegral.fpDimNat`, `IsIntegral`, `IsPFusion`,
  `exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral`,
  `exists_nat_eq_frobeniusPerronDim_of_isAdjoint_of_isWeaklyIntegral`,
  `isIntegral_adjointSubcat_of_isWeaklyIntegral`.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory
open Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject
universe w w' v u

/-! ### Simple-Support Object Properties -/

section SimpleSetObjProp
variable {C : Type u} [Category.{v} C] [Abelian C]
private theorem iso_comp_ne_zero {X Y X' Y' : C} (eX : X' ≅ X) (eY : Y ≅ Y') {f : X ⟶ Y}
    (hf : f ≠ 0) : eX.hom ≫ f ≫ eY.hom ≠ 0 := fun h0 ↦ hf <| by
  simpa only [Category.assoc, zero_comp, comp_zero, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using congrArg (fun m ↦ eX.inv ≫ m ≫ eY.inv) h0
/-- `P.FullSubcategory` is essentially small whenever `C` is. -/
instance instEssentiallySmallFullSubcategory (P : ObjectProperty C) [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} P.FullSubcategory := inferInstance
/-- Morphism spaces in `P.FullSubcategory` are finite-dimensional over `k` when they are in `C`. -/
instance instFiniteDimensionalHomFullSubcategory (k : Type w') [DivisionRing k] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (P : ObjectProperty C) (X Y : P.FullSubcategory) :
    FiniteDimensional k (X ⟶ Y) :=
  (LinearEquiv.mk ⟨⟨fun f : X ⟶ Y ↦ f.hom, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun g ↦ P.homMk g) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm.finiteDimensional

section ClosedProp
variable (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderSubobjects]
/-- An object in `P.FullSubcategory` is simple iff its underlying object in `C` is simple. -/
@[simp, grind =] theorem simple_iff_simple_obj {P : ObjectProperty C} [P.ContainsZero]
    [P.IsClosedUnderSubobjects]
    (A : P.FullSubcategory) : Simple A ↔ Simple A.obj := by
  have _ : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  refine ⟨fun hA ↦ ⟨fun {Z} f _ ↦ ?_⟩, fun hA ↦ by
    have _ : Simple (P.ι.obj A) := hA; exact P.ι.simple_of_simple_obj A⟩
  let f' : (⟨Z, P.prop_of_mono f A.property⟩ : P.FullSubcategory) ⟶ A := P.homMk f
  have _ : Mono f' := P.ι.mono_of_mono_map (by simpa [f'] using ‹Mono f›)
  change IsIso (P.ι.map f') ↔ f ≠ 0
  rw [isIso_iff_of_reflects_iso f' P.ι, Simple.mono_isIso_iff_nonzero f', ne_eq, ne_eq, not_iff_not]
  exact ⟨fun h0 ↦ by simpa [f'] using congrArg P.ι.map h0,
    fun h0 ↦ P.ι.map_injective (by simpa [f'] using h0)⟩
/-- Explicit bijection between simple classes of `P.FullSubcategory` and `{ S // P S.repr }`. -/
def simpleClassesFullSubcategoryEquiv :
    SimpleClasses P.FullSubcategory ≃ { S : SimpleClasses C // P S.repr } where
  toFun S :=
    let _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).1 S.2
    ⟨SimpleClasses.classOf S.repr.obj,
      P.prop_of_iso (SimpleClasses.classOfReprIso S.repr.obj).symm S.repr.property⟩
  invFun S :=
    let _ : Simple (⟨S.1.repr, S.2⟩ : P.FullSubcategory) :=
      (simple_iff_simple_obj ⟨S.1.repr, S.2⟩).2 S.1.2
    SimpleClasses.classOf (⟨S.1.repr, S.2⟩ : P.FullSubcategory)
  left_inv S := by
    let _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).1 S.2
    dsimp only; conv_rhs => rw [← SimpleClasses.classOf_repr S]
    rw [SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨P.isoMk (SimpleClasses.classOfReprIso S.repr.obj)⟩
  right_inv S := by
    apply Subtype.ext; let X : P.FullSubcategory := ⟨S.1.repr, S.2⟩
    let _ : Simple X := (simple_iff_simple_obj X).2 S.1.2
    let _ : Simple (SimpleClasses.classOf X).repr.obj := (simple_iff_simple_obj _).1 inferInstance
    dsimp only; conv_rhs => rw [← SimpleClasses.classOf_repr S.1]
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
      ⟨P.ι.mapIso (SimpleClasses.classOfReprIso X)⟩
/-- Representative isomorphism for `simpleClassesFullSubcategoryEquiv`. -/
def simpleClassesFullSubcategoryEquivReprIso (S : SimpleClasses P.FullSubcategory) :
    (simpleClassesFullSubcategoryEquiv P S).1.repr ≅ S.repr.obj :=
  let _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).1 S.2
  SimpleClasses.classOfReprIso S.repr.obj
/-- Representative isomorphism for `(simpleClassesFullSubcategoryEquiv P).symm`. -/
def simpleClassesFullSubcategoryEquivSymmReprIso (S : { S : SimpleClasses C // P S.repr }) :
    ((simpleClassesFullSubcategoryEquiv P).symm S).repr.obj ≅ S.1.repr :=
  let _ : Simple (⟨S.1.repr, S.2⟩ : P.FullSubcategory) :=
    (simple_iff_simple_obj ⟨S.1.repr, S.2⟩).2 S.1.2
  P.ι.mapIso (SimpleClasses.classOfReprIso (⟨S.1.repr, S.2⟩ : P.FullSubcategory))
/-- Action of `simpleClassesFullSubcategoryEquiv` on `SimpleClasses.classOf X`. -/
@[simp] theorem simpleClassesFullSubcategoryEquiv_classOf (X : P.FullSubcategory) [Simple X] :
    (simpleClassesFullSubcategoryEquiv P (SimpleClasses.classOf X)).1 =
      let _ : Simple X.obj := (simple_iff_simple_obj X).1 inferInstance
      SimpleClasses.classOf X.obj := by
  let _ : Simple X.obj := (simple_iff_simple_obj X).1 inferInstance
  let _ : Simple (SimpleClasses.classOf X).repr.obj := (simple_iff_simple_obj _).1 inferInstance
  exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
    ⟨P.ι.mapIso (SimpleClasses.classOfReprIso X)⟩
/-- Evaluation of `(simpleClassesFullSubcategoryEquiv P).symm`. -/
@[simp] theorem simpleClassesFullSubcategoryEquiv_symm_apply
    (S : { S : SimpleClasses C // P S.repr }) :
    (simpleClassesFullSubcategoryEquiv P).symm S =
      let _ : Simple (⟨S.1.repr, S.2⟩ : P.FullSubcategory) :=
        (simple_iff_simple_obj ⟨S.1.repr, S.2⟩).2 S.1.2
      SimpleClasses.classOf (⟨S.1.repr, S.2⟩ : P.FullSubcategory) := rfl
/-- `P.FullSubcategory` has finitely many simple classes when `C` does. -/
instance instFiniteSimpleClassesFullSubcategory [Finite (SimpleClasses C)] :
    Finite (SimpleClasses P.FullSubcategory) :=
  Finite.of_equiv _ (simpleClassesFullSubcategoryEquiv P).symm
/-- `Fintype` instance on `SimpleClasses P.FullSubcategory` inherited from `C`. -/
instance instFintypeSimpleClassesFullSubcategory [Fintype (SimpleClasses C)] :
    Fintype (SimpleClasses P.FullSubcategory) := by
  classical
  exact Fintype.ofEquiv _ (simpleClassesFullSubcategoryEquiv P).symm
end ClosedProp
variable [IsFiniteSemisimpleCategory C]
/-- Objects in `C` whose simple constituents all lie in `J : Set (SimpleClasses C)`. -/
def simpleSetObjProp (J : Set (SimpleClasses C)) : ObjectProperty C :=
  fun X ↦ ∀ S : SimpleClasses C, simpleMultiplicities X S ≠ 0 → S ∈ J
/-- Definitional unfolding of `simpleSetObjProp`. -/
theorem simpleSetObjProp_def (J : Set (SimpleClasses C)) :
    simpleSetObjProp J = fun X ↦ ∀ S : SimpleClasses C, simpleMultiplicities X S ≠ 0 → S ∈ J := rfl
/-- Membership characterization of `simpleSetObjProp`. -/
@[grind =] theorem simpleSetObjProp_iff (J : Set (SimpleClasses C)) (X : C) :
    simpleSetObjProp J X ↔ ∀ S : SimpleClasses C, simpleMultiplicities X S ≠ 0 → S ∈ J := Iff.rfl
/-- A simple object satisfies `simpleSetObjProp J` iff its class belongs to `J`. -/
@[simp, grind =] theorem simpleSetObjProp_simple_iff (J : Set (SimpleClasses C)) (X : C)
    [Simple X] : simpleSetObjProp J X ↔ SimpleClasses.classOf X ∈ J := by
  refine ⟨fun h ↦ h (SimpleClasses.classOf X) (by simp), fun h S hS ↦ ?_⟩
  rw [simpleMultiplicities_simple] at hS
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hS))]
/-- `S.repr` satisfies `simpleSetObjProp J` iff `S ∈ J`. -/
@[grind =] theorem simpleSetObjProp_repr_iff (J : Set (SimpleClasses C))
    (S : SimpleClasses C) : simpleSetObjProp J S.repr ↔ S ∈ J := by
  rw [simpleSetObjProp_simple_iff, SimpleClasses.classOf_repr]
/-- `simpleSetObjProp J` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsSimpleSetObjProp (J : Set (SimpleClasses C)) :
    (simpleSetObjProp J).IsClosedUnderIsomorphisms where
  of_iso e hX S hS := hX S (by rwa [simpleMultiplicities_eq_of_iso e])
/-- `simpleSetObjProp J` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsSimpleSetObjProp (J : Set (SimpleClasses C)) :
    (simpleSetObjProp J).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY S hS := by
    rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
    obtain ⟨g, hg⟩ := hS; refine hY S ?_
    rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact ⟨g ≫ f, fun h0 ↦ hg ((cancel_mono f).mp (by simpa using h0))⟩
/-- `simpleSetObjProp J` is closed under quotients. -/
instance instIsClosedUnderQuotientsSimpleSetObjProp (J : Set (SimpleClasses C)) :
    (simpleSetObjProp J).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX S hS := by
    rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff,
      exists_nonzero_from_simple_iff_exists_nonzero_to_simple] at hS
    obtain ⟨g, hg⟩ := hS; refine hX S ?_
    rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff,
      exists_nonzero_from_simple_iff_exists_nonzero_to_simple]
    exact ⟨f ≫ g, fun h0 ↦ hg ((cancel_epi f).mp (by simpa using h0))⟩
/-- `simpleSetObjProp J` contains the zero object. -/
instance instContainsZeroSimpleSetObjProp (J : Set (SimpleClasses C)) :
    (simpleSetObjProp J).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun _ hS ↦ by simp at hS⟩
/-- `simpleSetObjProp J` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsSimpleSetObjProp (J : Set (SimpleClasses C)) :
    (simpleSetObjProp J).IsClosedUnderBinaryProducts :=
  (simpleSetObjProp J).isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY S hS ↦ by
    rw [simpleMultiplicities_biprod, Finsupp.add_apply] at hS
    by_cases hSX : simpleMultiplicities X S ≠ 0
    · exact hX S hSX
    · push Not at hSX; exact hY S (by omega)
/-- `simpleSetObjProp J` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsSimpleSetObjProp (J : Set (SimpleClasses C)) :
    (simpleSetObjProp J).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'
/-- Any full subcategory containing zero and closed under subobjects, quotients, and finite
products is finite semisimple. -/
instance instIsFiniteSemisimpleCategoryFullSubcategoryOfClosed {P : ObjectProperty C}
    [P.ContainsZero] [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    [P.IsClosedUnderFiniteProducts] : IsFiniteSemisimpleCategory P.FullSubcategory where
  exists_biproduct_simples X := by
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X.obj
    let _ := hι; let _ := hf; let _ := hbf
    let f' : ι → P.FullSubcategory := fun a ↦ ⟨f a,
      have _ : Mono (biproduct.ι f a ≫ d.inv) :=
        mono_of_ne_zero_from_simple (biproduct_ι_comp_inv_ne_zero d a)
      P.prop_of_mono (biproduct.ι f a ≫ d.inv) X.property⟩
    let _ : HasFiniteBiproducts P.FullSubcategory := Abelian.hasFiniteBiproducts
    have _ : PreservesBiproduct f' P.ι := preservesBiproduct_of_preservesProduct P.ι
    exact ⟨ι, inferInstance, f', fun a ↦ (simple_iff_simple_obj (f' a)).2 (hf a), inferInstance,
      ⟨P.ι.preimageIso (d ≪≫ (P.ι.mapBiproduct f').symm)⟩⟩
/-- `(simpleSetObjProp J).FullSubcategory` is finite semisimple. -/
instance instIsFiniteSemisimpleCategorySimpleSetObjProp (J : Set (SimpleClasses C)) :
    IsFiniteSemisimpleCategory (simpleSetObjProp J).FullSubcategory := inferInstance
end SimpleSetObjProp

/-! ### Fusion Subcategories and Categorical Permanence -/

section FusionSubcategoryDef
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
/-- A **fusion subcategory** of `C` is a replete full monoidal subcategory containing zero, closed
under subobjects, quotients, finite products, tensor unit/products, and right and left duals. -/
class IsFusionSubcategory (P : ObjectProperty C) : Prop extends
    P.IsClosedUnderIsomorphisms, P.ContainsZero, P.IsClosedUnderSubobjects,
    P.IsClosedUnderQuotients, P.IsClosedUnderFiniteProducts, P.IsMonoidal where
  /-- Closure under right duals. -/
  prop_rightDual : ∀ X : C, P X → P Xᘁ
  /-- Closure under left duals. -/
  prop_leftDual : ∀ X : C, P X → P (ᘁX)
/-- Characterization of `IsFusionSubcategory P` in terms of its closure axioms. -/
theorem isFusionSubcategory_iff (P : ObjectProperty C) :
    IsFusionSubcategory P ↔
      P.IsClosedUnderIsomorphisms ∧ P.ContainsZero ∧ P.IsClosedUnderSubobjects ∧
        P.IsClosedUnderQuotients ∧ P.IsClosedUnderFiniteProducts ∧ P.IsMonoidal ∧
        (∀ X : C, P X → P Xᘁ) ∧ (∀ X : C, P X → P (ᘁX)) :=
  ⟨fun h ↦ ⟨h.toIsClosedUnderIsomorphisms, h.toContainsZero, h.toIsClosedUnderSubobjects,
      h.toIsClosedUnderQuotients, h.toIsClosedUnderFiniteProducts, h.toIsMonoidal,
      h.prop_rightDual, h.prop_leftDual⟩, fun ⟨_, _, _, _, _, _, hr, hl⟩ ↦ ⟨hr, hl⟩⟩
/-- Closure of a fusion subcategory under right duals. -/
theorem IsFusionSubcategory.rightDual {P : ObjectProperty C} [IsFusionSubcategory P] {X : C}
    (hX : P X) : P Xᘁ := IsFusionSubcategory.prop_rightDual X hX
/-- Closure of a fusion subcategory under left duals. -/
theorem IsFusionSubcategory.leftDual {P : ObjectProperty C} [IsFusionSubcategory P] {X : C}
    (hX : P X) : P (ᘁX) := IsFusionSubcategory.prop_leftDual X hX
/-- Every fusion subcategory `P` equals `simpleSetObjProp { S | P S.repr }`. -/
theorem IsFusionSubcategory.eq_simpleSetObjProp [Abelian C] [IsFiniteSemisimpleCategory C]
    (P : ObjectProperty C) [IsFusionSubcategory P] :
    P = simpleSetObjProp { S : SimpleClasses C | P S.repr } := by
  ext X
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf; let _ := hbf
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  refine ⟨fun hX S hS ↦ ?_, fun hX ↦ ?_⟩
  · rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
    obtain ⟨g, hg⟩ := hS; have _ : Mono g := mono_of_ne_zero_from_simple hg
    exact P.prop_of_mono g hX
  · exact P.prop_of_iso (d ≪≫ biproduct.isoProduct f).symm <| P.prop_product fun a ↦
      P.prop_of_iso (SimpleClasses.classOfReprIso (f a)) (hX _
        ((simpleMultiplicities_apply_classOf_ne_zero_iff X (f a)).mpr
          ⟨_, biproduct_ι_comp_inv_ne_zero d a⟩))
end FusionSubcategoryDef

section SimpleSetFusion
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C]
private theorem simple_leftDual_constituent {X : C} {S : SimpleClasses C}
    (hS : simpleMultiplicities (ᘁX) S ≠ 0) : simpleMultiplicities X S.dual ≠ 0 := by
  rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
  obtain ⟨f, hf⟩ := hS
  obtain ⟨h, hh⟩ := exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mpr
    ⟨fᘁ, fun h0 ↦ hf <| rightAdjointMate_injective (h0.trans rightAdjointMate_zero.symm)⟩
  rw [← SimpleClasses.classOf_repr S.dual, simpleMultiplicities_apply_classOf_ne_zero_iff]
  exact ⟨(SimpleClasses.dualReprIso S).hom ≫ h,
    fun h0 ↦ hh ((cancel_epi (SimpleClasses.dualReprIso S).hom).mp (by simpa using h0))⟩
variable [Simple (𝟙_ C)]
private theorem simple_rightDual_constituent {X : C} {S : SimpleClasses C}
    (hS : simpleMultiplicities Xᘁ S ≠ 0) : simpleMultiplicities X S.dual ≠ 0 := by
  rw [← SimpleClasses.classOf_repr S, simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
  obtain ⟨f, hf⟩ := hS
  have hlf : (ᘁf : X ⟶ ᘁS.repr) ≠ 0 := fun h0 ↦ hf <| by
    rw [← rightAdjointMate_leftAdjointMate f, h0, rightAdjointMate_zero]
  obtain ⟨eS⟩ := nonempty_iso_rightDual_rightDual S.repr
  have hiso : (ᘁS.repr) ≅ S.reprᘁ := leftDualIso HasLeftDual.exact (exactPairingCongrRight eS)
  obtain ⟨h, hh⟩ := exists_nonzero_from_simple_iff_exists_nonzero_to_simple.mpr
    ⟨(ᘁf) ≫ hiso.hom, fun h0 ↦ hlf ((cancel_mono hiso.hom).mp (by simpa using h0))⟩
  rw [← SimpleClasses.classOf_repr S.dual, simpleMultiplicities_apply_classOf_ne_zero_iff]
  exact ⟨(SimpleClasses.dualReprIso S).hom ≫ h,
    fun h0 ↦ hh ((cancel_epi (SimpleClasses.dualReprIso S).hom).mp (by simpa using h0))⟩
/-- `simpleSetObjProp J` is a fusion subcategory iff `J` contains `[𝟙_ C]` and is closed under
tensor constituents and duality `S ↦ S.dual`. -/
theorem isFusionSubcategory_simpleSetObjProp_iff (J : Set (SimpleClasses C)) :
    IsFusionSubcategory (simpleSetObjProp J) ↔
      SimpleClasses.classOf (𝟙_ C) ∈ J ∧
      (∀ S ∈ J, ∀ T ∈ J, ∀ U : SimpleClasses C,
        simpleMultiplicities (S.repr ⊗ T.repr) U ≠ 0 → U ∈ J) ∧
      (∀ S ∈ J, S.dual ∈ J) := by
  refine ⟨fun h ↦ ⟨(simpleSetObjProp_simple_iff J (𝟙_ C)).mp h.prop_unit,
    fun S hS T hT U hU ↦ h.prop_tensor _ _ ((simpleSetObjProp_repr_iff J S).mpr hS)
      ((simpleSetObjProp_repr_iff J T).mpr hT) U hU, fun S hS ↦ ?_⟩,
    fun ⟨hunit, htensor, hdual⟩ ↦ ?_⟩
  · have hcl := (simpleSetObjProp_simple_iff J S.reprᘁ).mp
      (h.prop_rightDual _ ((simpleSetObjProp_repr_iff J S).mpr hS))
    rwa [← SimpleClasses.dual_classOf, SimpleClasses.classOf_repr] at hcl
  · have _ : (simpleSetObjProp J).IsMonoidal :=
      { prop_unit := (simpleSetObjProp_simple_iff J (𝟙_ C)).mpr hunit
        prop_tensor := fun X Y hX hY U hU ↦ by
          rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
          obtain ⟨f, hf⟩ := hU
          obtain ⟨W, hW, g, jW, hg, hjW⟩ := exists_simple_of_nonzero_to_tensor_left hf
          let _ := hW
          obtain ⟨V, hV, g', jV, hg', hjV⟩ := exists_simple_of_nonzero_to_tensor_right hg
          let _ := hV
          refine htensor _ (hX _ ((simpleMultiplicities_apply_classOf_ne_zero_iff X W).mpr
            ⟨jW, hjW⟩)) _ (hY _ ((simpleMultiplicities_apply_classOf_ne_zero_iff Y V).mpr
            ⟨jV, hjV⟩)) U ?_
          rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff]
          let e := tensorIso (SimpleClasses.classOfReprIso W).symm
            (SimpleClasses.classOfReprIso V).symm
          exact ⟨g' ≫ e.hom, fun h0 ↦ hg' ((cancel_mono e.hom).mp (by simpa using h0))⟩ }
    exact
      { prop_rightDual := fun _ hX S hS ↦ by
          simpa only [SimpleClasses.dual_dual] using
            hdual S.dual (hX S.dual (simple_rightDual_constituent hS))
        prop_leftDual := fun _ hX S hS ↦ by
          simpa only [SimpleClasses.dual_dual] using
            hdual S.dual (hX S.dual (simple_leftDual_constituent hS)) }
end SimpleSetFusion

/-! ### Inherited Rigid, Pivotal, Spherical, Balanced, Ribbon, and Dimension Structures -/

section InheritedStructures
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (P : ObjectProperty C) [IsFusionSubcategory P]
/-- A fusion subcategory inherits a rigid structure whose duals are the ambient duals. -/
@[instance_reducible] def fullSubcategoryRigidCategory : RigidCategory P.FullSubcategory where
  rightDual X := ⟨⟨X.objᘁ, IsFusionSubcategory.rightDual X.property⟩⟩
  leftDual X := ⟨⟨ᘁX.obj, IsFusionSubcategory.leftDual X.property⟩⟩
attribute [local instance] fullSubcategoryRigidCategory
private theorem rightMate_fullSubcategory_eq {X X' Y Y' : P.FullSubcategory}
    (pX : ExactPairing X.obj X'.obj) (pY : ExactPairing Y.obj Y'.obj)
    (qX : ExactPairing X X') (qY : ExactPairing Y Y')
    (heX : (@ExactPairing.evaluation P.FullSubcategory _ _ X X' qX).hom =
      @ExactPairing.evaluation C _ _ X.obj X'.obj pX)
    (heY : (@ExactPairing.evaluation P.FullSubcategory _ _ Y Y' qY).hom =
      @ExactPairing.evaluation C _ _ Y.obj Y'.obj pY)
    (f : X ⟶ Y) : (ExactPairing.rightMate qX qY f).hom = ExactPairing.rightMate pX pY f.hom := by
  refine @ExactPairing.rightHom_ext C _ _ X.obj X'.obj Y'.obj pX _ _ ?_
  have h1 := congrArg InducedCategory.Hom.hom
    (@ExactPairing.rightMate_comp_evaluation P.FullSubcategory _ _ X X' Y Y' qX qY f)
  change (ExactPairing.rightMate qX qY f).hom ▷ X.obj ≫
      (@ExactPairing.evaluation P.FullSubcategory _ _ X X' qX).hom =
    Y'.obj ◁ f.hom ≫ (@ExactPairing.evaluation P.FullSubcategory _ _ Y Y' qY).hom at h1
  rw [heX, heY] at h1
  exact h1.trans (@ExactPairing.rightMate_comp_evaluation C _ _ X.obj X'.obj Y.obj Y'.obj pX pY
    f.hom).symm
private lemma eval_fullSubcategory_hom (X : P.FullSubcategory) :
    (ε_ X (Xᘁ)).hom = ε_ X.obj X.objᘁ :=
  ObjectProperty.exactPairingFullSubcategory_evaluation_hom X
    ⟨X.objᘁ, IsFusionSubcategory.rightDual X.property⟩
private lemma coeval_fullSubcategory_hom (X : P.FullSubcategory) :
    (η_ X (Xᘁ)).hom = η_ X.obj X.objᘁ :=
  ObjectProperty.exactPairingFullSubcategory_coevaluation_hom X
    ⟨X.objᘁ, IsFusionSubcategory.rightDual X.property⟩
/-- Right adjoint mates in `P.FullSubcategory` agree with ambient right adjoint mates. -/
theorem rightAdjointMate_fullSubcategory {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (fᘁ).hom = (f.hom)ᘁ := by
  rw [rightAdjointMate_eq_rightMate f, rightAdjointMate_eq_rightMate f.hom]
  exact rightMate_fullSubcategory_eq P _ _ _ _
    (eval_fullSubcategory_hom P X) (eval_fullSubcategory_hom P Y) f
private lemma tensor_eval_fullSubcategory (X Y : P.FullSubcategory) :
    (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom = ε_ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) := by
  have h1 : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) = (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫
      Yᘁ ◁ ((α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom) ≫ ε_ Y Yᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  have h2 : ε_ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) = (α_ Y.objᘁ X.objᘁ (X.obj ⊗ Y.obj)).hom ≫
      Y.objᘁ ◁ ((α_ X.objᘁ X.obj Y.obj).inv ≫ ε_ X.obj X.objᘁ ▷ Y.obj ≫ (λ_ Y.obj).hom) ≫
        ε_ Y.obj Y.objᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  rw [h1, h2]
  change (α_ Y.objᘁ X.objᘁ (X.obj ⊗ Y.obj)).hom ≫
      Y.objᘁ ◁ ((α_ X.objᘁ X.obj Y.obj).inv ≫ (ε_ X Xᘁ).hom ▷ Y.obj ≫ (λ_ Y.obj).hom) ≫
      (ε_ Y Yᘁ).hom = _
  rw [eval_fullSubcategory_hom P X, eval_fullSubcategory_hom P Y]
private lemma doubleRightDual_ε_fullSubcategory :
    (Functor.LaxMonoidal.ε (doubleRightDualFunctor P.FullSubcategory)).hom =
      Functor.LaxMonoidal.ε (doubleRightDualFunctor C) := by
  rw [doubleRightDualFunctor_ε, doubleRightDualFunctor_ε]
  let pP := (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
  let pC := (RightRigidCategory.rightDual (𝟙_ C)).exact
  let U₁ := (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).rightDual
  have hi : ((rightDualIso pP exactPairingUnit).inv).hom =
      (rightDualIso pC exactPairingUnit).inv := by
    rw [ExactPairing.rightDualIso_inv, ExactPairing.rightDualIso_inv]
    exact rightMate_fullSubcategory_eq P pC exactPairingUnit pP exactPairingUnit
      (eval_fullSubcategory_hom P (𝟙_ P.FullSubcategory)) rfl (𝟙 _)
  have hh : ((rightDualIso pP exactPairingUnit).hom).hom =
      (rightDualIso pC exactPairingUnit).hom := by
    rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom]
    exact rightMate_fullSubcategory_eq P exactPairingUnit pC exactPairingUnit pP
      rfl (eval_fullSubcategory_hom P (𝟙_ P.FullSubcategory)) (𝟙 _)
  exact congrArg₂ (· ≫ ·) hi ((rightMate_fullSubcategory_eq P
    (RightRigidCategory.rightDual (RightRigidCategory.rightDual (𝟙_ C)).rightDual).exact pC
    (RightRigidCategory.rightDual U₁).exact pP (eval_fullSubcategory_hom P U₁)
    (eval_fullSubcategory_hom P (𝟙_ P.FullSubcategory))
    (rightDualIso pP exactPairingUnit).hom).trans (congrArg (ExactPairing.rightMate _ _) hh))
private lemma doubleRightDual_μ_fullSubcategory (X Y : P.FullSubcategory) :
    (Functor.LaxMonoidal.μ (doubleRightDualFunctor P.FullSubcategory) X Y).hom =
      Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X.obj Y.obj := by
  rw [doubleRightDualFunctor_μ, doubleRightDualFunctor_μ]
  have hti : ((rightDualTensorIso (Yᘁ : P.FullSubcategory) (Xᘁ : P.FullSubcategory)).inv).hom =
      (rightDualTensorIso (Y.objᘁ : C) (X.objᘁ : C)).inv := by
    refine @ExactPairing.rightHom_ext C _ _ (Y.objᘁ ⊗ X.objᘁ) ((Y.objᘁ ⊗ X.objᘁ)ᘁ)
      ((X.objᘁ)ᘁ ⊗ (Y.objᘁ)ᘁ) HasRightDual.exact _ _ ?_
    have h1 := congrArg InducedCategory.Hom.hom
      (rightDualTensorIso_inv_whiskerRight_evaluation
        (Yᘁ : P.FullSubcategory) (Xᘁ : P.FullSubcategory))
    change ((rightDualTensorIso (Yᘁ : P.FullSubcategory)
          (Xᘁ : P.FullSubcategory)).inv).hom ▷ (Y.objᘁ ⊗ X.objᘁ) ≫
        (ε_ ((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory))
          (((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory))ᘁ)).hom =
      (ε_ ((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory))
        ((((Xᘁ : P.FullSubcategory)ᘁ) ⊗ ((Yᘁ : P.FullSubcategory)ᘁ)))).hom at h1
    rw [eval_fullSubcategory_hom P ((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory)),
      tensor_eval_fullSubcategory P (Yᘁ : P.FullSubcategory) (Xᘁ : P.FullSubcategory)] at h1
    exact h1.trans (rightDualTensorIso_inv_whiskerRight_evaluation (Y.objᘁ : C) (X.objᘁ : C)).symm
  have hth : ((rightDualTensorIso X Y).hom).hom = (rightDualTensorIso X.obj Y.obj).hom := by
    refine @ExactPairing.rightHom_ext C _ _ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ)
      ((X.obj ⊗ Y.obj)ᘁ) inferInstance _ _ ?_
    have h1 := congrArg InducedCategory.Hom.hom (rightDualTensorIso_hom_whiskerRight_evaluation X Y)
    change ((rightDualTensorIso X Y).hom).hom ▷ (X.obj ⊗ Y.obj) ≫
        (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom = (ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ)).hom at h1
    rw [eval_fullSubcategory_hom P (X ⊗ Y), tensor_eval_fullSubcategory P X Y] at h1
    exact h1.trans (rightDualTensorIso_hom_whiskerRight_evaluation X.obj Y.obj).symm
  exact congrArg₂ (· ≫ ·) hti
    ((rightAdjointMate_fullSubcategory P (rightDualTensorIso X Y).hom).trans
      (congrArg rightAdjointMate hth))
/-- A fusion subcategory of a pivotal category inherits a pivotal structure. -/
@[instance_reducible]
def fullSubcategoryPivotalCategory [PivotalCategory C] : PivotalCategory P.FullSubcategory where
  pivotalIso := NatIso.ofComponents (fun X ↦ P.isoMk (pivotalIsoApp X.obj))
    (fun f ↦ ObjectProperty.hom_ext _ <| by
      change f.hom ≫ (pivotalIsoApp _).hom = (pivotalIsoApp _).hom ≫ ((fᘁ)ᘁ).hom
      rw [rightAdjointMate_fullSubcategory P (fᘁ), rightAdjointMate_fullSubcategory P f]
      exact pivotalIsoApp_hom_naturality f.hom)
  pivotalIso_isMonoidal :=
    { unit := ObjectProperty.hom_ext _ (by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp]
        exact (pivotalIsoApp_unit_hom (C := C)).trans (doubleRightDual_ε_fullSubcategory P).symm)
      tensor := fun X Y ↦ ObjectProperty.hom_ext _ (by
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp]
        exact (pivotalIsoApp_tensor_hom X.obj Y.obj).trans
          (congrArg (((pivotalIsoApp X.obj).hom ⊗ₘ (pivotalIsoApp Y.obj).hom) ≫ ·)
            (doubleRightDual_μ_fullSubcategory P X Y).symm)) }
attribute [local instance] fullSubcategoryPivotalCategory
/-- Left traces in `P.FullSubcategory` agree with ambient left traces. -/
theorem leftTrace_fullSubcategory [PivotalCategory C] {X : P.FullSubcategory} (f : X ⟶ X) :
    (leftTrace f).hom = leftTrace f.hom := by
  rw [leftTrace_eq_pivotalIsoApp f, leftTrace_eq_pivotalIsoApp f.hom]
  have hinv : ((pivotalIsoApp X).inv).hom = (pivotalIsoApp X.obj).inv := by
    rw [← pivotalIso_inv_app]; rfl
  change (η_ (Xᘁ) ((Xᘁ)ᘁ)).hom ≫ X.objᘁ ◁ ((pivotalIsoApp X).inv).hom ≫
      X.objᘁ ◁ f.hom ≫ (ε_ X (Xᘁ)).hom = _
  rw [coeval_fullSubcategory_hom P (Xᘁ), eval_fullSubcategory_hom P X, hinv]; rfl
/-- Left dimensions in `P.FullSubcategory` agree with ambient left dimensions. -/
theorem leftDim_fullSubcategory [PivotalCategory C] (X : P.FullSubcategory) :
    (leftDim X).hom = leftDim X.obj := by
  rw [← leftTrace_id, ← leftTrace_id]; exact leftTrace_fullSubcategory P (𝟙 X)
/-- Right traces in `P.FullSubcategory` agree with ambient right traces. -/
theorem rightTrace_fullSubcategory [PivotalCategory C] {X : P.FullSubcategory} (f : X ⟶ X) :
    (rightTrace f).hom = rightTrace f.hom := by
  rw [rightTrace_eq_pivotalIsoApp f, rightTrace_eq_pivotalIsoApp f.hom]
  have hhom : ((pivotalIsoApp X).hom).hom = (pivotalIsoApp X.obj).hom := by
    rw [← pivotalIso_hom_app]; rfl
  change (η_ X (Xᘁ)).hom ≫ f.hom ▷ X.objᘁ ≫ ((pivotalIsoApp X).hom).hom ▷ X.objᘁ ≫
      (ε_ (Xᘁ) ((Xᘁ)ᘁ)).hom = _
  rw [coeval_fullSubcategory_hom P X, eval_fullSubcategory_hom P (Xᘁ), hhom]; rfl
/-- Right dimensions in `P.FullSubcategory` agree with ambient right dimensions. -/
theorem rightDim_fullSubcategory [PivotalCategory C] (X : P.FullSubcategory) :
    (rightDim X).hom = rightDim X.obj := by
  rw [← rightTrace_id, ← rightTrace_id]; exact rightTrace_fullSubcategory P (𝟙 X)
/-- A fusion subcategory of a spherical category inherits a spherical structure. -/
instance fullSubcategorySphericalCategory [PivotalCategory C] [SphericalCategory C] :
    SphericalCategory P.FullSubcategory where
  leftTrace_eq_rightTrace f := ObjectProperty.hom_ext _ <| (leftTrace_fullSubcategory P f).trans
    ((SphericalCategory.leftTrace_eq_rightTrace f.hom).trans (rightTrace_fullSubcategory P f).symm)
/-- Quantum dimensions in `P.FullSubcategory` agree with ambient quantum dimensions. -/
theorem quantumDim_fullSubcategory [PivotalCategory C] [SphericalCategory C]
    (X : P.FullSubcategory) : (quantumDim X).hom = quantumDim X.obj := by
  rw [quantumDim_eq_leftDim, quantumDim_eq_leftDim]; exact leftDim_fullSubcategory P X
/-- A fusion subcategory of a balanced braided category inherits a balanced structure. -/
@[instance_reducible]
def fullSubcategoryBalancedCategory [BraidedCategory C] [BalancedCategory C] :
    BalancedCategory P.FullSubcategory where
  twist := NatIso.ofComponents (fun X ↦ P.isoMk (BalancedCategory.twist.app X.obj))
    (fun f ↦ ObjectProperty.hom_ext _ (BalancedCategory.twist.hom.naturality f.hom))
  twist_tensor X Y := ObjectProperty.hom_ext _ (BalancedCategory.twist_tensor X.obj Y.obj)
attribute [local instance] fullSubcategoryBalancedCategory
/-- A fusion subcategory of a ribbon category inherits a ribbon structure. -/
instance fullSubcategoryRibbonCategory [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] :
    RibbonCategory P.FullSubcategory where
  twist_rightDual X := ObjectProperty.hom_ext _ <| by
    rw [rightAdjointMate_fullSubcategory P]; exact RibbonCategory.twist_rightDual X.obj
/-- The tensor unit of a fusion subcategory is simple when the ambient tensor unit is simple. -/
instance instSimpleUnitFullSubcategory [Abelian C] [Simple (𝟙_ C)] :
    Simple (𝟙_ P.FullSubcategory) := (simple_iff_simple_obj (𝟙_ P.FullSubcategory)).2 inferInstance
/-- Frobenius–Perron dimensions in a fusion subcategory agree with ambient dimensions. -/
theorem frobeniusPerronDim_fullSubcategory_eq (k : Type w') [Field k] [IsAlgClosed k] [Abelian C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
    [Finite (SimpleClasses C)] (X : P.FullSubcategory) :
    frobeniusPerronDim.{w} k X = frobeniusPerronDim.{w} k X.obj := by
  let χ : SplitK0.{w} P.FullSubcategory →+* ℝ :=
    (SplitK0.frobeniusPerronChar.{w} k C).comp (SplitK0.mapRingHom P.ι)
  have hval := DFunLike.congr_fun (SplitK0.eq_frobeniusPerronChar.{w} k (χ := χ) fun S ↦ by
    simpa only [χ, RingHom.comp_apply, SplitK0.simpleBasis_apply, SplitK0.mapRingHom_of,
      ObjectProperty.ι_obj, SplitK0.frobeniusPerronChar_of] using
      frobeniusPerronDim_nonneg k S.repr.obj) (SplitK0.of X)
  simpa only [χ, RingHom.comp_apply, SplitK0.mapRingHom_of, ObjectProperty.ι_obj,
    SplitK0.frobeniusPerronChar_of] using hval.symm
/-- Global Frobenius–Perron dimension of `P.FullSubcategory` as a filtered sum over `C`. -/
theorem frobeniusPerronGlobalDim_fullSubcategory (k : Type w') [Field k] [IsAlgClosed k]
    [Abelian C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]
    [DecidablePred (fun S : SimpleClasses C ↦ P S.repr)] :
    frobeniusPerronGlobalDim.{w} k P.FullSubcategory =
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr),
        frobeniusPerronDim.{w} k S.repr ^ 2 := by
  rw [frobeniusPerronGlobalDim_def, Fintype.sum_equiv (simpleClassesFullSubcategoryEquiv P) _
    (fun S : { S : SimpleClasses C // P S.repr } ↦ frobeniusPerronDim.{w} k S.1.repr ^ 2) fun S ↦ by
      rw [frobeniusPerronDim_fullSubcategory_eq P k S.repr,
        frobeniusPerronDim_eq_of_iso k (simpleClassesFullSubcategoryEquivReprIso P S).symm]]
  exact (Finset.sum_subtype (Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr))
    (fun _ ↦ by simp) (fun S ↦ frobeniusPerronDim.{w} k S.repr ^ 2)).symm
end InheritedStructures

/-! ### Invertible Simple Classes and Pointed Fusion Subcategories -/

section InvertibleAndPointed
variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)]
/-- A simple isomorphism class `S` is **invertible** if its Frobenius–Perron dimension is `1`. -/
def IsInvertibleSimpleClass (S : SimpleClasses C) : Prop := frobeniusPerronDim.{w} k S.repr = 1
omit [MonoidalLinear k C] in
/-- Definitional unfolding of `IsInvertibleSimpleClass`. -/
theorem isInvertibleSimpleClass_def (S : SimpleClasses C) :
    IsInvertibleSimpleClass.{w} k S ↔ frobeniusPerronDim.{w} k S.repr = 1 := Iff.rfl
omit [MonoidalLinear k C] in
/-- Characterization of `IsInvertibleSimpleClass`. -/
@[simp, grind =] theorem isInvertibleSimpleClass_iff (S : SimpleClasses C) :
    IsInvertibleSimpleClass.{w} k S ↔ frobeniusPerronDim.{w} k S.repr = 1 := Iff.rfl
private theorem nonempty_iso_of_fpdim_one {X S : C} [Simple S]
    (hX : frobeniusPerronDim.{w} k X = 1)
    (hmul : 1 ≤ simpleMultiplicities X (SimpleClasses.classOf S)) : Nonempty (X ≅ S) := by
  classical
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _; let cS := SimpleClasses.classOf S
  have hsum := frobeniusPerronDim_eq_sum.{w} k X
  rw [hX, ← Finset.add_sum_erase _ _ (Finset.mem_univ cS)] at hsum
  have hSge : 1 ≤ frobeniusPerronDim.{w} k cS.repr :=
    one_le_frobeniusPerronDim k (Simple.not_isZero _)
  have hnn : ∀ T, 0 ≤ (simpleMultiplicities X T : ℝ) * frobeniusPerronDim.{w} k T.repr := fun T ↦
    mul_nonneg (Nat.cast_nonneg _) (frobeniusPerronDim_pos_of_simple k T.repr).le
  have hrest_nn := Finset.sum_nonneg fun T (_ : T ∈ Finset.univ.erase cS) ↦ hnn T
  have hmul_eq : simpleMultiplicities X cS = 1 :=
    le_antisymm (by exact_mod_cast (show (simpleMultiplicities X cS : ℝ) ≤ 1 by nlinarith)) hmul
  have h1 : (simpleMultiplicities X cS : ℝ) = 1 := by exact_mod_cast hmul_eq
  have hrest_zero : ∑ T ∈ Finset.univ.erase cS,
      (simpleMultiplicities X T : ℝ) * frobeniusPerronDim.{w} k T.repr = 0 := by nlinarith
  rw [nonempty_iso_iff_simpleMultiplicities_eq]; ext T
  rw [simpleMultiplicities_simple S, Finsupp.single_apply]
  by_cases hT : cS = T
  · subst hT; simp [hmul_eq]
  · rw [ite_eq_right (fun h ↦ absurd h hT)]
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun U _ ↦ hnn U).mp hrest_zero T
      (Finset.mem_erase.mpr ⟨Ne.symm hT, Finset.mem_univ T⟩)) with h0 | h0
    · exact_mod_cast h0
    · exact absurd h0 (frobeniusPerronDim_pos_of_simple k T.repr).ne'
/-- A simple class `S` is invertible iff `S ⊗ Sᘁ ≅ 𝟙_ C`. -/
theorem isInvertibleSimpleClass_iff_nonempty_iso_unit (S : SimpleClasses C) :
    IsInvertibleSimpleClass.{w} k S ↔ Nonempty (S.repr ⊗ S.reprᘁ ≅ 𝟙_ C) := by
  classical
  refine ⟨fun hS ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hmul : simpleMultiplicities (S.repr ⊗ S.reprᘁ) (SimpleClasses.classOf (𝟙_ C)) = 1 := by
      rw [← fusionCoeff_eq_simpleMultiplicities_tensor_rightDual k
        (SimpleClasses.classOf (𝟙_ C)) S S, ← fusionMatrix_apply, fusionMatrix_classOf_unit,
        Matrix.one_apply_eq]
    exact nonempty_iso_of_fpdim_one k
      (by rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual, hS, mul_one])
      (hmul ▸ le_rfl)
  · have h := frobeniusPerronDim_eq_of_iso.{w} k e
    rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual,
      frobeniusPerronDim_tensorUnit] at h
    have hpos := frobeniusPerronDim_pos_of_simple.{w} k S.repr
    rw [isInvertibleSimpleClass_iff]; nlinarith
/-- Any object of Frobenius–Perron dimension `1` is simple. -/
theorem simple_of_frobeniusPerronDim_eq_one {X : C}
    (hX : frobeniusPerronDim.{w} k X = 1) : Simple X := by
  have hnz : ¬IsZero X := by rw [← frobeniusPerronDim_eq_zero_iff.{w} k]; linarith
  obtain ⟨S, _, f, hf⟩ := exists_simple_hom_ne_zero hnz
  obtain ⟨e⟩ := nonempty_iso_of_fpdim_one k hX
    (Nat.one_le_iff_ne_zero.mpr ((simpleMultiplicities_apply_classOf_ne_zero_iff X S).mpr ⟨f, hf⟩))
  exact Simple.of_iso e
variable (C) in
/-- The subtype of invertible simple isomorphism classes $G(\mathcal{C})$ of `C`. -/
abbrev InvertibleSimpleClasses := { S : SimpleClasses C // IsInvertibleSimpleClass.{w} k S }
/-- The tensor product of two invertible simple representatives is simple. -/
theorem simple_tensorObj_of_isInvertibleSimpleClass {S T : SimpleClasses C}
    (hS : IsInvertibleSimpleClass.{w} k S) (hT : IsInvertibleSimpleClass.{w} k T) :
    Simple (S.repr ⊗ T.repr) :=
  simple_of_frobeniusPerronDim_eq_one k <| by rw [frobeniusPerronDim_tensorObj, hS, hT, mul_one]
omit [MonoidalLinear k C] in
/-- The unit class is invertible. -/
theorem isInvertibleSimpleClass_unit :
    IsInvertibleSimpleClass.{w} k (SimpleClasses.classOf (𝟙_ C)) := by
  rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso _),
    frobeniusPerronDim_tensorUnit]
/-- The dual of an invertible simple class is invertible. -/
theorem isInvertibleSimpleClass_dual {S : SimpleClasses C} (hS : IsInvertibleSimpleClass.{w} k S) :
    IsInvertibleSimpleClass.{w} k S.dual := by
  rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_eq_of_iso k (SimpleClasses.dualReprIso S),
    frobeniusPerronDim_rightDual]; exact hS
/-- The simple class of the tensor product of two invertible simple classes is invertible. -/
theorem isInvertibleSimpleClass_tensor {S T : SimpleClasses C}
    (hS : IsInvertibleSimpleClass.{w} k S) (hT : IsInvertibleSimpleClass.{w} k T) :
    let _ : Simple (S.repr ⊗ T.repr) := simple_tensorObj_of_isInvertibleSimpleClass k hS hT
    IsInvertibleSimpleClass.{w} k (SimpleClasses.classOf (S.repr ⊗ T.repr)) := by
  let _ : Simple (S.repr ⊗ T.repr) := simple_tensorObj_of_isInvertibleSimpleClass k hS hT
  rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso _),
    frobeniusPerronDim_tensorObj, hS, hT, mul_one]
/-- The group structure on `InvertibleSimpleClasses k C` given by tensor product and duality. -/
instance instGroupInvertibleSimpleClasses : Group (InvertibleSimpleClasses.{w} k C) where
  one := ⟨SimpleClasses.classOf (𝟙_ C), isInvertibleSimpleClass_unit k⟩
  mul g h :=
    let _ : Simple (g.1.repr ⊗ h.1.repr) := simple_tensorObj_of_isInvertibleSimpleClass k g.2 h.2
    ⟨SimpleClasses.classOf (g.1.repr ⊗ h.1.repr), isInvertibleSimpleClass_tensor k g.2 h.2⟩
  inv g := ⟨g.1.dual, isInvertibleSimpleClass_dual k g.2⟩
  mul_assoc a b c := Subtype.ext <| by
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k a.2 b.2
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k b.2 c.2
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k
      (isInvertibleSimpleClass_tensor k a.2 b.2) c.2
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k a.2
      (isInvertibleSimpleClass_tensor k b.2 c.2)
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
      ⟨whiskerRightIso (SimpleClasses.classOfReprIso _) c.1.repr ≪≫
        α_ a.1.repr b.1.repr c.1.repr ≪≫
        whiskerLeftIso a.1.repr (SimpleClasses.classOfReprIso _).symm⟩
  one_mul a := Subtype.ext <| by
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k (isInvertibleSimpleClass_unit k) a.2
    change SimpleClasses.classOf ((SimpleClasses.classOf (𝟙_ C)).repr ⊗ a.1.repr) = a.1
    conv_rhs => rw [← SimpleClasses.classOf_repr a.1]
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
      ⟨whiskerRightIso (SimpleClasses.classOfReprIso (𝟙_ C)) a.1.repr ≪≫ λ_ a.1.repr⟩
  mul_one a := Subtype.ext <| by
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k a.2 (isInvertibleSimpleClass_unit k)
    change SimpleClasses.classOf (a.1.repr ⊗ (SimpleClasses.classOf (𝟙_ C)).repr) = a.1
    conv_rhs => rw [← SimpleClasses.classOf_repr a.1]
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
      ⟨whiskerLeftIso a.1.repr (SimpleClasses.classOfReprIso (𝟙_ C)) ≪≫ ρ_ a.1.repr⟩
  inv_mul_cancel a := Subtype.ext <| by
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k (isInvertibleSimpleClass_dual k a.2) a.2
    obtain ⟨e⟩ := (isInvertibleSimpleClass_iff_nonempty_iso_unit k a.1.dual).mp
      (isInvertibleSimpleClass_dual k a.2)
    obtain ⟨e2⟩ := nonempty_iso_rightDual_rightDual a.1.repr
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
      ⟨whiskerLeftIso a.1.dual.repr (e2 ≪≫ (SimpleClasses.dualReprIso a.1).rightAdjointMate) ≪≫ e⟩
/-- The unit of `InvertibleSimpleClasses k C` is `[𝟙_ C]`. -/
@[simp] theorem invertibleSimpleClasses_one_val :
    ((1 : InvertibleSimpleClasses.{w} k C) : SimpleClasses C) = SimpleClasses.classOf (𝟙_ C) := rfl
/-- The inverse of `g` in `InvertibleSimpleClasses k C` is `g.1.dual`. -/
@[simp] theorem invertibleSimpleClasses_inv_val (g : InvertibleSimpleClasses.{w} k C) :
    (g⁻¹ : InvertibleSimpleClasses.{w} k C).1 = g.1.dual := rfl
/-- Representative isomorphism `(g * h).1.repr ≅ g.1.repr ⊗ h.1.repr`. -/
def invertibleSimpleClassesMulReprIso (g h : InvertibleSimpleClasses.{w} k C) :
    (g * h).1.repr ≅ g.1.repr ⊗ h.1.repr :=
  let _ := simple_tensorObj_of_isInvertibleSimpleClass k g.2 h.2
  SimpleClasses.classOfReprIso (g.1.repr ⊗ h.1.repr)
/-- When `SplitK0 C` is commutative, `InvertibleSimpleClasses k C` is an abelian group. -/
@[instance_reducible]
def commGroupInvertibleSimpleClassesOfCommRing (hcomm : ∀ x y : SplitK0.{w} C, x * y = y * x) :
    CommGroup (InvertibleSimpleClasses.{w} k C) where
  mul_comm g h := Subtype.ext <| by
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k g.2 h.2
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k h.2 g.2
    change SimpleClasses.classOf (g.1.repr ⊗ h.1.repr) = SimpleClasses.classOf (h.1.repr ⊗ g.1.repr)
    rw [SimpleClasses.classOf_eq_iff_nonempty_iso, ← SplitK0.of_eq_of_iff_nonempty_iso.{w},
      ← SplitK0.of_mul_of, ← SplitK0.of_mul_of]; exact hcomm _ _
/-- In a braided fusion category, `InvertibleSimpleClasses k C` is an abelian group. -/
instance instCommGroupInvertibleSimpleClasses [BraidedCategory C] :
    CommGroup (InvertibleSimpleClasses.{w} k C) :=
  commGroupInvertibleSimpleClassesOfCommRing k fun x y ↦ mul_comm x y
/-- `Fintype` instance on `InvertibleSimpleClasses k C`. -/
instance instFintypeInvertibleSimpleClasses : Fintype (InvertibleSimpleClasses.{w} k C) :=
  Fintype.ofFinite _
variable (C) in
/-- The **pointed fusion subcategory** $\mathcal{C}_{\mathrm{pt}}$ of `C`. -/
def pointedSubcatProp : ObjectProperty C :=
  simpleSetObjProp { S : SimpleClasses C | IsInvertibleSimpleClass.{w} k S }
omit [MonoidalLinear k C] in
/-- Definitional unfolding of `pointedSubcatProp`. -/
theorem pointedSubcatProp_def :
    pointedSubcatProp.{w} k C =
      simpleSetObjProp { S : SimpleClasses C | IsInvertibleSimpleClass.{w} k S } := rfl
/-- `pointedSubcatProp k C` is a fusion subcategory. -/
instance instIsFusionSubcategoryPointedSubcatProp :
    IsFusionSubcategory (pointedSubcatProp.{w} k C) := by
  rw [pointedSubcatProp_def, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨isInvertibleSimpleClass_unit k, fun S hS T hT U hU ↦ ?_,
    fun _ hS ↦ isInvertibleSimpleClass_dual k hS⟩
  let _ := simple_tensorObj_of_isInvertibleSimpleClass k hS hT
  rw [simpleMultiplicities_simple] at hU
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hU))]
  exact isInvertibleSimpleClass_tensor k hS hT
/-- The fusion subcategory generated by any subgroup `H ≤ InvertibleSimpleClasses k C`. -/
def pointedSubgroupProp (H : Subgroup (InvertibleSimpleClasses.{w} k C)) : ObjectProperty C :=
  simpleSetObjProp { S : SimpleClasses C | ∃ g : H, g.1.1 = S }
/-- Definitional unfolding of `pointedSubgroupProp`. -/
theorem pointedSubgroupProp_def (H : Subgroup (InvertibleSimpleClasses.{w} k C)) :
    pointedSubgroupProp.{w} k H =
      simpleSetObjProp { S : SimpleClasses C | ∃ g : H, g.1.1 = S } := rfl
/-- Every subgroup `H` of `InvertibleSimpleClasses k C` defines a fusion subcategory. -/
instance instIsFusionSubcategoryPointedSubgroupProp
    (H : Subgroup (InvertibleSimpleClasses.{w} k C)) :
    IsFusionSubcategory (pointedSubgroupProp.{w} k H) := by
  rw [pointedSubgroupProp_def, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨⟨1, rfl⟩, ?_, ?_⟩
  · rintro S ⟨⟨g, hg⟩, rfl⟩ T ⟨⟨h, hh⟩, rfl⟩ U hU
    let _ := simple_tensorObj_of_isInvertibleSimpleClass k g.2 h.2
    rw [simpleMultiplicities_simple] at hU
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hU))]
    exact ⟨⟨g * h, H.mul_mem hg hh⟩, rfl⟩
  · rintro _ ⟨⟨g, hg⟩, rfl⟩; exact ⟨⟨g⁻¹, H.inv_mem hg⟩, rfl⟩
variable (C) in
/-- A fusion category `C` is **pointed** if every simple class is invertible. -/
def IsPointedFusion : Prop := ∀ S : SimpleClasses C, IsInvertibleSimpleClass.{w} k S
omit [MonoidalLinear k C] in
/-- Characterization of `IsPointedFusion`. -/
@[simp, grind =] theorem isPointedFusion_iff :
    IsPointedFusion.{w} k C ↔ ∀ S : SimpleClasses C, IsInvertibleSimpleClass.{w} k S := Iff.rfl
variable (C) in
/-- A fusion category `C` is **perfect** if every invertible simple class equals `[𝟙_ C]`. -/
def IsPerfectFusion : Prop :=
  ∀ S : SimpleClasses C, IsInvertibleSimpleClass.{w} k S → S = SimpleClasses.classOf (𝟙_ C)
omit [MonoidalLinear k C] in
/-- Characterization of `IsPerfectFusion`. -/
@[simp, grind =] theorem isPerfectFusion_iff :
    IsPerfectFusion.{w} k C ↔
      ∀ S : SimpleClasses C, IsInvertibleSimpleClass.{w} k S → S = SimpleClasses.classOf (𝟙_ C) :=
  Iff.rfl
/-- `C` is perfect iff `InvertibleSimpleClasses k C` is a subsingleton. -/
theorem isPerfectFusion_iff_subsingleton :
    IsPerfectFusion.{w} k C ↔ Subsingleton (InvertibleSimpleClasses.{w} k C) :=
  ⟨fun h ↦ ⟨fun a b ↦ Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩,
   fun _ S hS ↦ congrArg Subtype.val
     (Subsingleton.elim (⟨S, hS⟩ : InvertibleSimpleClasses.{w} k C) 1)⟩
end InvertibleAndPointed

section PointedGlobalDim
variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)]
private theorem frobeniusPerronGlobalDim_of_all_invertible (P : ObjectProperty C)
    [IsFusionSubcategory P] (hP : ∀ S : SimpleClasses C, P S.repr → IsInvertibleSimpleClass.{w} k S)
    {α : Type*} (e : α ≃ { S : SimpleClasses C // P S.repr }) :
    let _ := fullSubcategoryRigidCategory P
    frobeniusPerronGlobalDim.{w} k P.FullSubcategory = (Nat.card α : ℝ) := by
  classical
  let _ := fullSubcategoryRigidCategory P; dsimp only
  rw [frobeniusPerronGlobalDim_fullSubcategory P k]
  have h1 : ∀ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr),
      frobeniusPerronDim.{w} k S.repr ^ 2 = 1 :=
    fun S hS ↦ by rw [hP S (Finset.mem_filter.mp hS).2, one_pow]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
  have e' : { S : SimpleClasses C // P S.repr } ≃
      { S : SimpleClasses C // S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ P S.repr) } :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_coe]
/-- Global Frobenius–Perron dimension of `(pointedSubgroupProp k H).FullSubcategory`. -/
theorem frobeniusPerronGlobalDim_pointedSubgroupProp
    (H : Subgroup (InvertibleSimpleClasses.{w} k C)) :
    let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w} k H)
    frobeniusPerronGlobalDim.{w} k (pointedSubgroupProp.{w} k H).FullSubcategory =
      (Nat.card H : ℝ) :=
  frobeniusPerronGlobalDim_of_all_invertible k (pointedSubgroupProp.{w} k H)
    (fun S hS ↦ by obtain ⟨g, rfl⟩ := (simpleSetObjProp_repr_iff _ S).mp hS; exact g.1.2)
    { toFun := fun g ↦ ⟨g.1.1, (simpleSetObjProp_repr_iff _ _).mpr ⟨g, rfl⟩⟩
      invFun := fun S ↦ ((simpleSetObjProp_repr_iff _ S.1).mp S.2).choose
      left_inv := fun g ↦ Subtype.ext <| Subtype.ext
        (show ((⟨g, rfl⟩ : ∃ h : H, h.1.1 = g.1.1).choose : H).1.1 = g.1.1 from
          (⟨g, rfl⟩ : ∃ h : H, h.1.1 = g.1.1).choose_spec)
      right_inv := fun S ↦ Subtype.ext ((simpleSetObjProp_repr_iff _ S.1).mp S.2).choose_spec }
/-- Global Frobenius–Perron dimension of the pointed subcategory equals `|G(C)|`. -/
theorem frobeniusPerronGlobalDim_pointedSubcat :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k C)
    frobeniusPerronGlobalDim.{w} k (pointedSubcatProp.{w} k C).FullSubcategory =
      (Nat.card (InvertibleSimpleClasses.{w} k C) : ℝ) :=
  frobeniusPerronGlobalDim_of_all_invertible k (pointedSubcatProp.{w} k C)
    (fun S hS ↦ (simpleSetObjProp_repr_iff _ S).mp hS)
    (Equiv.subtypeEquivRight fun S ↦ (simpleSetObjProp_repr_iff
      { T : SimpleClasses C | IsInvertibleSimpleClass.{w} k T } S).symm)
/-- `C` is perfect iff `FPdim(C_pt) = 1`. -/
theorem isPerfectFusion_iff_frobeniusPerronGlobalDim_pointedSubcat_eq_one :
    let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k C)
    IsPerfectFusion.{w} k C ↔
      frobeniusPerronGlobalDim.{w} k (pointedSubcatProp.{w} k C).FullSubcategory = 1 := by
  let _ := fullSubcategoryRigidCategory (pointedSubcatProp.{w} k C)
  dsimp only; rw [frobeniusPerronGlobalDim_pointedSubcat k, isPerfectFusion_iff_subsingleton]
  have h1 : (Nat.card (InvertibleSimpleClasses.{w} k C) : ℝ) = 1 ↔
      Nat.card (InvertibleSimpleClasses.{w} k C) = 1 := by exact_mod_cast Iff.rfl
  rw [h1, Nat.card_eq_one_iff_unique]
  exact ⟨fun hsub ↦ ⟨hsub, ⟨1⟩⟩, fun ⟨hsub, _⟩ ↦ hsub⟩
end PointedGlobalDim

/-! ### Adjoint Subcategory, Universal Grading Dimensions, and Nilpotency -/

section AdjointDef
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C]
variable (C) in
/-- The **adjoint fusion subcategory** $\mathcal{C}_{\mathrm{ad}}$ of `C`. -/
def adjointSubcatProp : ObjectProperty C :=
  simpleSetObjProp { S : SimpleClasses C | S.IsAdjoint }
/-- Definitional unfolding of `adjointSubcatProp`. -/
theorem adjointSubcatProp_def :
    adjointSubcatProp C = simpleSetObjProp { S : SimpleClasses C | S.IsAdjoint } := rfl
end AdjointDef

section AdjointClosureDefs
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  [RightRigidCategory C]
/-- Inductive predicate for the adjoint simple closure of a set `J` of simple classes. -/
inductive AdjointSimpleClosurePred (J : Set (SimpleClasses C)) : SimpleClasses C → Prop
  /-- Every simple constituent of `X ⊗ Xᘁ` for `X ∈ J` lies in the adjoint closure. -/
  | of_tensor_rightDual (X U : SimpleClasses C) (hX : X ∈ J)
      (f : U.repr ⟶ X.repr ⊗ X.reprᘁ) (hf : f ≠ 0) : AdjointSimpleClosurePred J U
  /-- Every simple constituent of a tensor product of two classes in the closure lies in it. -/
  | of_tensor (A B U : SimpleClasses C) (f : U.repr ⟶ A.repr ⊗ B.repr) :
      AdjointSimpleClosurePred J A → AdjointSimpleClosurePred J B → f ≠ 0 →
      AdjointSimpleClosurePred J U
/-- The adjoint simple closure of `J`, as a `Set (SimpleClasses C)`. -/
def adjointSimpleClosure (J : Set (SimpleClasses C)) : Set (SimpleClasses C) :=
  { U | AdjointSimpleClosurePred J U }
/-- Membership characterization of `adjointSimpleClosure`. -/
@[simp, grind =] theorem mem_adjointSimpleClosure_iff (J : Set (SimpleClasses C))
    (U : SimpleClasses C) : U ∈ adjointSimpleClosure J ↔ AdjointSimpleClosurePred J U := Iff.rfl
/-- `adjointSimpleClosure` is monotone in `J`. -/
theorem adjointSimpleClosure_mono {J₁ J₂ : Set (SimpleClasses C)} (h : J₁ ⊆ J₂) :
    adjointSimpleClosure J₁ ⊆ adjointSimpleClosure J₂ := fun _ hU ↦ by
  induction hU with
  | of_tensor_rightDual X U hX f hf => exact .of_tensor_rightDual X U (h hX) f hf
  | of_tensor A B U f _ _ hf hA hB => exact .of_tensor A B U f hA hB hf
variable (C) in
/-- The **upper (descending) adjoint series** of simple class sets of `C`. -/
def upperCentralSeriesSimpleSet : ℕ → Set (SimpleClasses C)
  | 0 => Set.univ
  | n + 1 => adjointSimpleClosure (upperCentralSeriesSimpleSet n)
/-- Base case of `upperCentralSeriesSimpleSet`. -/
@[simp] theorem upperCentralSeriesSimpleSet_zero :
    upperCentralSeriesSimpleSet C 0 = Set.univ := rfl
/-- Inductive step of `upperCentralSeriesSimpleSet`. -/
@[simp] theorem upperCentralSeriesSimpleSet_succ (n : ℕ) :
    upperCentralSeriesSimpleSet C (n + 1) =
      adjointSimpleClosure (upperCentralSeriesSimpleSet C n) := rfl
/-- `upperCentralSeriesSimpleSet C 1` is the set of adjoint simple classes. -/
theorem upperCentralSeriesSimpleSet_one :
    upperCentralSeriesSimpleSet C 1 = { S : SimpleClasses C | S.IsAdjoint } := by
  ext S; simp only [upperCentralSeriesSimpleSet_succ, upperCentralSeriesSimpleSet_zero,
    mem_adjointSimpleClosure_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | of_tensor_rightDual X U _ f hf => exact .of_tensor_rightDual X U f hf
    | of_tensor A B U f _ _ hf hA hB => exact .of_tensor A B U f hA hB hf
  · induction h with
    | of_tensor_rightDual X U f hf => exact .of_tensor_rightDual X U trivial f hf
    | of_tensor A B U f _ _ hf hA hB => exact .of_tensor A B U f hA hB hf
variable (C) in
/-- A fusion category `C` is **nilpotent** if its upper central series reaches `{[𝟙_ C]}`. -/
def IsNilpotentFusion [Simple (𝟙_ C)] : Prop :=
  ∃ n : ℕ, upperCentralSeriesSimpleSet C n = {SimpleClasses.classOf (𝟙_ C)}
/-- Characterization of `IsNilpotentFusion`. -/
@[simp, grind =] theorem isNilpotentFusion_iff [Simple (𝟙_ C)] :
    IsNilpotentFusion C ↔
      ∃ n : ℕ, upperCentralSeriesSimpleSet C n = {SimpleClasses.classOf (𝟙_ C)} := Iff.rfl
end AdjointClosureDefs

section AdjointAndNilpotent
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
private theorem adjointSimpleClosure_image_subset (P : ObjectProperty C) [IsFusionSubcategory P]
    {J₁ : Set (SimpleClasses P.FullSubcategory)} {J₂ : Set (SimpleClasses C)}
    (hJ : ∀ X ∈ J₁, (simpleClassesFullSubcategoryEquiv P X).1 ∈ J₂) :
    let _ := fullSubcategoryRigidCategory P
    ∀ U ∈ adjointSimpleClosure J₁,
      (simpleClassesFullSubcategoryEquiv P U).1 ∈ adjointSimpleClosure J₂ := by
  let _ := fullSubcategoryRigidCategory P; dsimp only; intro U hU
  induction hU with
  | of_tensor_rightDual X U hX f hf =>
    let eX := simpleClassesFullSubcategoryEquivReprIso P X
    exact .of_tensor_rightDual _ _ (hJ X hX) _
      (iso_comp_ne_zero (simpleClassesFullSubcategoryEquivReprIso P U)
        (tensorIso eX.symm eX.rightAdjointMate) fun h0 ↦ hf (ObjectProperty.hom_ext _ h0))
  | of_tensor A B U f _ _ hf hA hB =>
    exact .of_tensor _ _ _ _ hA hB
      (iso_comp_ne_zero (simpleClassesFullSubcategoryEquivReprIso P U)
        (tensorIso (simpleClassesFullSubcategoryEquivReprIso P A).symm
          (simpleClassesFullSubcategoryEquivReprIso P B).symm)
        fun h0 ↦ hf (ObjectProperty.hom_ext _ h0))
private theorem upperCentralSeriesSimpleSet_fullSubcategory_subset (P : ObjectProperty C)
    [IsFusionSubcategory P] :
    let _ := fullSubcategoryRigidCategory P
    ∀ n : ℕ, ∀ S ∈ upperCentralSeriesSimpleSet P.FullSubcategory n,
      (simpleClassesFullSubcategoryEquiv P S).1 ∈ upperCentralSeriesSimpleSet C n := by
  let _ := fullSubcategoryRigidCategory P; dsimp only; intro n
  induction n with
  | zero => intro _ _; trivial
  | succ n ih => exact adjointSimpleClosure_image_subset P ih
variable [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
/-- `adjointSubcatProp C` is a fusion subcategory. -/
instance instIsFusionSubcategoryAdjointSubcatProp :
    IsFusionSubcategory (adjointSubcatProp C) := by
  rw [adjointSubcatProp_def, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨SimpleClasses.isAdjoint_classOf_unit, fun S hS T hT U hU ↦ ?_, fun _ hS ↦ hS.dual⟩
  rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
  obtain ⟨f, hf⟩ := hU; exact .of_tensor S T U f hS hT hf
private theorem mul_sum_sq_degree_eq (k : Type w') [Field k] [IsAlgClosed k] [Linear k C]
    [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [EssentiallySmall.{w} C]
    [Fintype (SimpleClasses C)] [DecidableEq (universalGradingGroup C)]
    (X : SimpleClasses C) (a b : universalGradingGroup C)
    (hab : universalGradingGroup.degree X * a = b) :
    frobeniusPerronDim.{w} k X.repr *
      ∑ T ∈ Finset.univ.filter (fun T : SimpleClasses C ↦ universalGradingGroup.degree T = a),
        frobeniusPerronDim.{w} k T.repr ^ 2 =
    ∑ T ∈ Finset.univ.filter (fun T : SimpleClasses C ↦ universalGradingGroup.degree T = a),
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = b),
        (fusionCoeff k X T S : ℝ) * frobeniusPerronDim.{w} k T.repr *
          frobeniusPerronDim.{w} k S.repr := by
  let d (S : SimpleClasses C) := frobeniusPerronDim.{w} k S.repr
  let F (g : universalGradingGroup C) :=
    Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = g)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hdegT : universalGradingGroup.degree T = a := (Finset.mem_filter.mp hT).2
  have hmul : d X * d T = ∑ S : SimpleClasses C, (fusionCoeff k X T S : ℝ) * d S := by
    have h := frobeniusPerronDim_eq_sum.{w} k (X.repr ⊗ T.repr)
    rw [frobeniusPerronDim_tensorObj] at h
    simpa only [d, fusionCoeff_eq_simpleMultiplicities k] using h
  have hfilt : ∑ S ∈ F b, (fusionCoeff k X T S : ℝ) * d S =
      ∑ S : SimpleClasses C, (fusionCoeff k X T S : ℝ) * d S := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS ↦ ?_
    have hfc : fusionCoeff k X T S = 0 := by
      by_contra hnz
      have hnz' : simpleMultiplicities (X.repr ⊗ T.repr) (SimpleClasses.classOf S.repr) ≠ 0 := by
        rw [SimpleClasses.classOf_repr, ← fusionCoeff_eq_simpleMultiplicities k]; exact hnz
      obtain ⟨f, hf⟩ := (simpleMultiplicities_apply_classOf_ne_zero_iff _ _).mp hnz'
      exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [universalGradingGroup.degree_mul X T S f hf, hdegT, hab]⟩)
    simp [hfc]
  calc d X * d T ^ 2 = (d X * d T) * d T := by ring
    _ = (∑ S ∈ F b, (fusionCoeff k X T S : ℝ) * d S) * d T := by rw [hmul, ← hfilt]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Every homogeneous component `C_g` of the universal grading has squared-FPdim sum equal to
`FPdim(C_ad)`. -/
theorem sum_sq_frobeniusPerronDim_of_degree_eq (k : Type w') [Field k] [IsAlgClosed k]
    [Linear k C] [MonoidalLinear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)] [DecidableEq (universalGradingGroup C)]
    (g : universalGradingGroup C) :
    let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
    ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = g),
      frobeniusPerronDim.{w} k S.repr ^ 2 =
    frobeniusPerronGlobalDim.{w} k (adjointSubcatProp C).FullSubcategory := by
  classical
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C); dsimp only
  obtain ⟨Xg, hXg⟩ := universalGradingGroup.degree_surjective (C := C) g
  have hXg_dual : frobeniusPerronDim.{w} k Xg.dual.repr = frobeniusPerronDim.{w} k Xg.repr := by
    rw [frobeniusPerronDim_eq_of_iso k (SimpleClasses.dualReprIso Xg), frobeniusPerronDim_rightDual]
  have hL := mul_sum_sq_degree_eq k Xg 1 g (by rw [hXg, mul_one])
  have hR := mul_sum_sq_degree_eq k Xg.dual g 1
    (by rw [universalGradingGroup.degree_dual, hXg, inv_mul_cancel])
  have hswap :
      ∑ T ∈ Finset.univ.filter (fun T : SimpleClasses C ↦ universalGradingGroup.degree T = 1),
        ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = g),
          (fusionCoeff k Xg T S : ℝ) * frobeniusPerronDim.{w} k T.repr *
            frobeniusPerronDim.{w} k S.repr =
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = g),
        ∑ T ∈ Finset.univ.filter (fun T : SimpleClasses C ↦ universalGradingGroup.degree T = 1),
          (fusionCoeff k Xg.dual S T : ℝ) * frobeniusPerronDim.{w} k S.repr *
            frobeniusPerronDim.{w} k T.repr := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by
      rw [fusionCoeff_dual_left k Xg S T]; ring
  have heq :
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = g),
        frobeniusPerronDim.{w} k S.repr ^ 2 =
      ∑ T ∈ Finset.univ.filter (fun T : SimpleClasses C ↦ universalGradingGroup.degree T = 1),
        frobeniusPerronDim.{w} k T.repr ^ 2 :=
    mul_left_cancel₀ (frobeniusPerronDim_pos_of_simple.{w} k Xg.repr).ne'
      (by rw [← hXg_dual, hR, ← hswap, ← hL, hXg_dual])
  rw [frobeniusPerronGlobalDim_fullSubcategory (adjointSubcatProp C) k]
  refine heq.trans (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext T; rw [Finset.mem_filter, Finset.mem_filter, adjointSubcatProp_def]
  simp only [Finset.mem_univ, true_and, universalGradingGroup.degree_eq_one_iff]
  exact (simpleSetObjProp_repr_iff { S : SimpleClasses C | S.IsAdjoint } T).symm
/-- Global Frobenius–Perron dimension factorization: `FPdim(C) = |U(C)| · FPdim(C_ad)`. -/
theorem frobeniusPerronGlobalDim_eq_card_universalGradingGroup_mul_adjoint
    (k : Type w') [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)] :
    let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
    frobeniusPerronGlobalDim.{w} k C =
      (Nat.card (universalGradingGroup C) : ℝ) *
        frobeniusPerronGlobalDim.{w} k (adjointSubcatProp C).FullSubcategory := by
  classical
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
  dsimp only; let _ : Fintype (universalGradingGroup C) := Fintype.ofFinite _
  rw [frobeniusPerronGlobalDim_def,
    ← Finset.sum_fiberwise_of_maps_to (g := universalGradingGroup.degree)
      (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [sum_sq_frobeniusPerronDim_of_degree_eq k]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
/-- If `simpleSetObjProp J` is a fusion subcategory, then `adjointSimpleClosure J ⊆ J`. -/
theorem adjointSimpleClosure_subset {J : Set (SimpleClasses C)}
    [IsFusionSubcategory (simpleSetObjProp J)] : adjointSimpleClosure J ⊆ J := by
  intro U hU
  have ⟨_, htensor, hdual⟩ := (isFusionSubcategory_simpleSetObjProp_iff J).mp inferInstance
  induction hU with
  | of_tensor_rightDual X U hX f hf =>
    refine htensor X hX X.dual (hdual X hX) U ?_
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact ⟨f ≫ X.repr ◁ (SimpleClasses.dualReprIso X).inv, fun h0 ↦ hf
      ((cancel_mono (X.repr ◁ (SimpleClasses.dualReprIso X).inv)).mp (by simpa using h0))⟩
  | of_tensor A B U f _ _ hf hA hB =>
    refine htensor A hA B hB U ?_
    rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact ⟨f, hf⟩
/-- For a fusion subcategory `P`, a simple class `S` of `P.FullSubcategory` is adjoint iff its
ambient class belongs to `adjointSimpleClosure { T | P T.repr }`. -/
theorem isAdjoint_fullSubcategory_iff (P : ObjectProperty C) [IsFusionSubcategory P]
    (S : SimpleClasses P.FullSubcategory) :
    let _ := fullSubcategoryRigidCategory P
    S.IsAdjoint ↔
      (simpleClassesFullSubcategoryEquiv P S).1 ∈
        adjointSimpleClosure { T : SimpleClasses C | P T.repr } := by
  let _ := fullSubcategoryRigidCategory P
  dsimp only; let J : Set (SimpleClasses C) := { T : SimpleClasses C | P T.repr }
  constructor
  · intro hS; induction hS with
    | of_tensor_rightDual X U f hf =>
      let eX := simpleClassesFullSubcategoryEquivReprIso P X
      exact .of_tensor_rightDual _ _ (simpleClassesFullSubcategoryEquiv P X).2 _
        (iso_comp_ne_zero (simpleClassesFullSubcategoryEquivReprIso P U)
          (tensorIso eX.symm eX.rightAdjointMate) fun h0 ↦ hf (ObjectProperty.hom_ext _ h0))
    | of_tensor A B U f _ _ hf hA hB =>
      exact .of_tensor _ _ _ _ hA hB
        (iso_comp_ne_zero (simpleClassesFullSubcategoryEquivReprIso P U)
          (tensorIso (simpleClassesFullSubcategoryEquivReprIso P A).symm
            (simpleClassesFullSubcategoryEquivReprIso P B).symm)
          fun h0 ↦ hf (ObjectProperty.hom_ext _ h0))
  · intro hS
    have hmain : ∀ U : SimpleClasses C, U ∈ adjointSimpleClosure J →
        ∃ (hUJ : U ∈ J), ((simpleClassesFullSubcategoryEquiv P).symm ⟨U, hUJ⟩).IsAdjoint := by
      intro U hU
      have _ : IsFusionSubcategory (simpleSetObjProp J) :=
        IsFusionSubcategory.eq_simpleSetObjProp P ▸ ‹IsFusionSubcategory P›
      induction hU with
      | of_tensor_rightDual X U hX f hf =>
        have hUJ : U ∈ J := adjointSimpleClosure_subset (.of_tensor_rightDual X U hX f hf)
        let eX := simpleClassesFullSubcategoryEquivSymmReprIso P ⟨X, hX⟩
        let eU := simpleClassesFullSubcategoryEquivSymmReprIso P ⟨U, hUJ⟩
        refine ⟨hUJ, .of_tensor_rightDual _ _ (P.homMk (eU.hom ≫ f ≫
            (tensorIso eX.symm eX.rightAdjointMate).hom)) fun h0 ↦
          iso_comp_ne_zero eU (tensorIso eX.symm eX.rightAdjointMate) hf
            (congrArg InducedCategory.Hom.hom h0)⟩
      | of_tensor A B U f hA hB hf ihA ihB =>
        obtain ⟨hAJ, hA'⟩ := ihA; obtain ⟨hBJ, hB'⟩ := ihB
        have hUJ : U ∈ J := adjointSimpleClosure_subset (.of_tensor A B U f hA hB hf)
        let eA := simpleClassesFullSubcategoryEquivSymmReprIso P ⟨A, hAJ⟩
        let eB := simpleClassesFullSubcategoryEquivSymmReprIso P ⟨B, hBJ⟩
        let eU := simpleClassesFullSubcategoryEquivSymmReprIso P ⟨U, hUJ⟩
        refine ⟨hUJ, .of_tensor _ _ _ (P.homMk (eU.hom ≫ f ≫ (tensorIso eA.symm eB.symm).hom))
          hA' hB' fun h0 ↦ iso_comp_ne_zero eU (tensorIso eA.symm eB.symm) hf
            (congrArg InducedCategory.Hom.hom h0)⟩
    obtain ⟨hUJ, hAdj⟩ := hmain (simpleClassesFullSubcategoryEquiv P S).1 hS
    rwa [(simpleClassesFullSubcategoryEquiv P).symm_apply_apply S] at hAdj
/-- `simpleSetObjProp (adjointSimpleClosure J)` is a fusion subcategory whenever
`simpleSetObjProp J` is. -/
instance instIsFusionSubcategoryAdjointSimpleClosure {J : Set (SimpleClasses C)}
    [IsFusionSubcategory (simpleSetObjProp J)] :
    IsFusionSubcategory (simpleSetObjProp (adjointSimpleClosure J)) := by
  let P := simpleSetObjProp J; let _ := fullSubcategoryRigidCategory P
  have hJP : { T : SimpleClasses C | P T.repr } = J := Set.ext fun T ↦ simpleSetObjProp_repr_iff J T
  rw [isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, fun S hS T hT U hU ↦ ?_, fun S hS ↦ ?_⟩
  · have h1 := (isAdjoint_fullSubcategory_iff P
      (SimpleClasses.classOf (𝟙_ P.FullSubcategory))).mp SimpleClasses.isAdjoint_classOf_unit
    rw [simpleClassesFullSubcategoryEquiv_classOf] at h1
    have hu : (let _ : Simple (𝟙_ P.FullSubcategory).obj :=
        (simple_iff_simple_obj (𝟙_ P.FullSubcategory)).1 inferInstance
        SimpleClasses.classOf (𝟙_ P.FullSubcategory).obj) = SimpleClasses.classOf (𝟙_ C) :=
      (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨Iso.refl _⟩
    rw [hu, hJP] at h1; exact h1
  · rw [← SimpleClasses.classOf_repr U, simpleMultiplicities_apply_classOf_ne_zero_iff] at hU
    obtain ⟨f, hf⟩ := hU; exact .of_tensor S T U f hS hT hf
  · have hSJ : S ∈ J := adjointSimpleClosure_subset hS
    let S' := (simpleClassesFullSubcategoryEquiv P).symm
      ⟨S, (simpleSetObjProp_repr_iff J S).mpr hSJ⟩
    have hS'adj : S'.IsAdjoint := (isAdjoint_fullSubcategory_iff P S').mpr <| by
      rw [Equiv.apply_symm_apply]; simpa only [hJP] using hS
    have hdual := (isAdjoint_fullSubcategory_iff P S'.dual).mp hS'adj.dual
    have heq : (simpleClassesFullSubcategoryEquiv P S'.dual).1 = S.dual := by
      let _ : Simple S'.dual.repr.obj := (simple_iff_simple_obj S'.dual.repr).1 S'.dual.2
      let _ : Simple S'.repr.obj := (simple_iff_simple_obj S'.repr).1 S'.2
      change SimpleClasses.classOf S'.dual.repr.obj = S.dual; rw [SimpleClasses.eq_dual_iff]
      exact ⟨SimpleClasses.classOfReprIso S'.dual.repr.obj ≪≫
        P.ι.mapIso (SimpleClasses.dualReprIso S') ≪≫
        (simpleClassesFullSubcategoryEquivSymmReprIso P
          ⟨S, (simpleSetObjProp_repr_iff J S).mpr hSJ⟩).rightAdjointMate.symm⟩
    rw [heq, hJP] at hdual; exact hdual
/-- Every term `upperCentralSeriesSimpleSet C n` defines a fusion subcategory. -/
instance instIsFusionSubcategoryUpperCentralSeries (n : ℕ) :
    IsFusionSubcategory (simpleSetObjProp (upperCentralSeriesSimpleSet C n)) := by
  induction n with
  | zero =>
    rw [upperCentralSeriesSimpleSet_zero, isFusionSubcategory_simpleSetObjProp_iff]
    exact ⟨trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  | succ n _ =>
    rw [upperCentralSeriesSimpleSet_succ]; exact instIsFusionSubcategoryAdjointSimpleClosure
/-- Every fusion subcategory of a nilpotent fusion category is nilpotent. -/
theorem isNilpotentFusion_fullSubcategory (P : ObjectProperty C) [IsFusionSubcategory P]
    (hC : IsNilpotentFusion C) :
    let _ := fullSubcategoryRigidCategory P
    IsNilpotentFusion P.FullSubcategory := by
  let _ := fullSubcategoryRigidCategory P; dsimp only; obtain ⟨n, hn⟩ := hC
  refine ⟨n, Set.ext fun S ↦ ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩⟩
  · have hmem := upperCentralSeriesSimpleSet_fullSubcategory_subset P n S hS
    rw [hn, Set.mem_singleton_iff] at hmem; rw [Set.mem_singleton_iff]
    exact (simpleClassesFullSubcategoryEquiv P).injective <| Subtype.ext <| by
      rw [simpleClassesFullSubcategoryEquiv_classOf]
      exact hmem.trans ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨Iso.refl _⟩)
  · rw [Set.mem_singleton_iff] at hS; subst hS
    exact ((isFusionSubcategory_simpleSetObjProp_iff
      (upperCentralSeriesSimpleSet P.FullSubcategory n)).mp inferInstance).1
end AdjointAndNilpotent

/-! ### Weak Integrality, Integrality, `p`-Fusion, and ENO Integrality Theorems -/

section WeakIntegrality
variable (k : Type w') [Field k] [IsAlgClosed k]
  (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)]
/-- A fusion category `C` is **weakly integral** if `FPdim(C) ∈ ℕ`. -/
def IsWeaklyIntegral : Prop := ∃ n : ℕ, frobeniusPerronGlobalDim.{w} k C = (n : ℝ)
/-- Definitional unfolding of `IsWeaklyIntegral`. -/
theorem isWeaklyIntegral_def :
    IsWeaklyIntegral.{w} k C ↔ ∃ n : ℕ, frobeniusPerronGlobalDim.{w} k C = (n : ℝ) := Iff.rfl
/-- Characterization of `IsWeaklyIntegral`. -/
@[simp, grind =] theorem isWeaklyIntegral_iff :
    IsWeaklyIntegral.{w} k C ↔ ∃ n : ℕ, frobeniusPerronGlobalDim.{w} k C = (n : ℝ) := Iff.rfl
/-- Weak integrality is equivalent to `FPdim(C) ∈ ℤ`. -/
theorem isWeaklyIntegral_iff_exists_int :
    IsWeaklyIntegral.{w} k C ↔ ∃ z : ℤ, frobeniusPerronGlobalDim.{w} k C = (z : ℝ) := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, by exact_mod_cast hn⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  have hge : (1 : ℝ) ≤ (z : ℝ) := hz ▸ one_le_frobeniusPerronGlobalDim.{w} k
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) by linarith)
  exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
/-- A fusion category `C` is **integral** if every simple class has natural-number FPdim. -/
def IsIntegral : Prop := ∀ S : SimpleClasses C, ∃ n : ℕ, frobeniusPerronDim.{w} k S.repr = (n : ℝ)
/-- Definitional unfolding of `IsIntegral`. -/
theorem isIntegral_def :
    IsIntegral.{w} k C ↔
      ∀ S : SimpleClasses C, ∃ n : ℕ, frobeniusPerronDim.{w} k S.repr = (n : ℝ) := Iff.rfl
/-- Characterization of `IsIntegral`. -/
@[simp, grind =] theorem isIntegral_iff :
    IsIntegral.{w} k C ↔
      ∀ S : SimpleClasses C, ∃ n : ℕ, frobeniusPerronDim.{w} k S.repr = (n : ℝ) := Iff.rfl
/-- A fusion category `C` is a **$p$-fusion category** if `p` is prime and `FPdim(C) = p^n`. -/
def IsPFusion (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ n : ℕ, frobeniusPerronGlobalDim.{w} k C = ((p ^ n : ℕ) : ℝ)
/-- Definitional unfolding of `IsPFusion`. -/
theorem isPFusion_def (p : ℕ) :
    IsPFusion.{w} k C p ↔
      Nat.Prime p ∧ ∃ n : ℕ, frobeniusPerronGlobalDim.{w} k C = ((p ^ n : ℕ) : ℝ) := Iff.rfl
/-- Characterization of `IsPFusion`. -/
@[simp, grind =] theorem isPFusion_iff (p : ℕ) :
    IsPFusion.{w} k C p ↔
      Nat.Prime p ∧ ∃ n : ℕ, frobeniusPerronGlobalDim.{w} k C = ((p ^ n : ℕ) : ℝ) := Iff.rfl
end WeakIntegrality

section WeakIntegralityLemmas
variable {k : Type w'} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)]
/-- The natural-number global Frobenius–Perron dimension of a weakly integral fusion category. -/
def IsWeaklyIntegral.fpDimNat (h : IsWeaklyIntegral.{w} k C) : ℕ := h.choose
/-- Specification of `IsWeaklyIntegral.fpDimNat`. -/
theorem IsWeaklyIntegral.fpDimNat_spec (h : IsWeaklyIntegral.{w} k C) :
    frobeniusPerronGlobalDim.{w} k C = (h.fpDimNat : ℝ) := h.choose_spec
/-- The natural-number global Frobenius–Perron dimension is positive. -/
theorem IsWeaklyIntegral.fpDimNat_pos (h : IsWeaklyIntegral.{w} k C) : 0 < h.fpDimNat := by
  have h1 := one_le_frobeniusPerronGlobalDim.{w} k (C := C)
  rw [h.fpDimNat_spec] at h1
  have : (1 : ℕ) ≤ h.fpDimNat := by exact_mod_cast h1
  omega
/-- Every integral fusion category is weakly integral. -/
theorem IsIntegral.isWeaklyIntegral (h : IsIntegral.{w} k C) : IsWeaklyIntegral.{w} k C := by
  choose f hf using h; refine ⟨∑ S : SimpleClasses C, f S ^ 2, ?_⟩
  rw [frobeniusPerronGlobalDim_def]; push_cast
  exact Finset.sum_congr rfl fun S _ ↦ by rw [hf S]
/-- Every `p`-fusion category is weakly integral. -/
theorem IsPFusion.isWeaklyIntegral {p : ℕ} (h : IsPFusion.{w} k C p) :
    IsWeaklyIntegral.{w} k C := ⟨p ^ h.2.choose, h.2.choose_spec⟩
variable [MonoidalLinear k C]
/-- Every nilpotent fusion category is weakly integral. -/
theorem isWeaklyIntegral_of_isNilpotentFusion (h : IsNilpotentFusion C) :
    IsWeaklyIntegral.{w} k C := by
  obtain ⟨n, hn⟩ := h
  suffices aux : ∀ (m : ℕ) (D : Type u) [Category.{v} D] [Abelian D] [MonoidalCategory D]
      [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [MonoidalLinear k D]
      [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
      [Simple (𝟙_ D)] [EssentiallySmall.{w} D] [Fintype (SimpleClasses D)],
      upperCentralSeriesSimpleSet D m = {SimpleClasses.classOf (𝟙_ D)} →
      IsWeaklyIntegral.{w} k D from aux n C hn
  intro m; induction m with
  | zero =>
    intro D _ _ _ _ _ _ _ _ _ _ _ _ hm
    rw [upperCentralSeriesSimpleSet_zero] at hm; refine ⟨1, ?_⟩; rw [frobeniusPerronGlobalDim_def]
    have hsub : Subsingleton (SimpleClasses D) := ⟨fun a b ↦ by
      have ha : a ∈ ({SimpleClasses.classOf (𝟙_ D)} : Set _) := by rw [← hm]; trivial
      have hb : b ∈ ({SimpleClasses.classOf (𝟙_ D)} : Set _) := by rw [← hm]; trivial
      exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm⟩
    have huniv : (Finset.univ : Finset (SimpleClasses D)) = {SimpleClasses.classOf (𝟙_ D)} := by
      ext S; simp [Subsingleton.elim S (SimpleClasses.classOf (𝟙_ D))]
    rw [huniv, Finset.sum_singleton,
      frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso _),
      frobeniusPerronDim_tensorUnit]; norm_num
  | succ m ih =>
    intro D _ _ _ _ _ _ _ _ _ _ _ _ hm
    let P := adjointSubcatProp D; let _ := fullSubcategoryRigidCategory P
    have hshift : ∀ r : ℕ, ∀ S ∈ upperCentralSeriesSimpleSet P.FullSubcategory r,
        (simpleClassesFullSubcategoryEquiv P S).1 ∈ upperCentralSeriesSimpleSet D (r + 1) := by
      intro r; induction r with
      | zero =>
        intro S _; rw [upperCentralSeriesSimpleSet_one, Set.mem_ofPred_eq]
        exact (simpleSetObjProp_repr_iff _ _).mp (simpleClassesFullSubcategoryEquiv P S).2
      | succ r ihr => exact adjointSimpleClosure_image_subset P ihr
    have hmP : upperCentralSeriesSimpleSet P.FullSubcategory m =
        {SimpleClasses.classOf (𝟙_ P.FullSubcategory)} := by
      ext S; refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
      · have hmem := hshift m S hS
        rw [hm, Set.mem_singleton_iff] at hmem; rw [Set.mem_singleton_iff]
        exact (simpleClassesFullSubcategoryEquiv P).injective <| Subtype.ext <| by
          rw [simpleClassesFullSubcategoryEquiv_classOf]
          exact hmem.trans ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨Iso.refl _⟩)
      · rw [Set.mem_singleton_iff] at hS; subst hS
        exact ((isFusionSubcategory_simpleSetObjProp_iff
          (upperCentralSeriesSimpleSet P.FullSubcategory m)).mp inferInstance).1
    obtain ⟨M, hM⟩ := ih P.FullSubcategory hmP
    refine ⟨Nat.card (universalGradingGroup D) * M, ?_⟩
    rw [frobeniusPerronGlobalDim_eq_card_universalGradingGroup_mul_adjoint k, hM]; push_cast; rfl

/-! ### Etingof–Nikshych–Ostrik Quadratic and Adjoint Integrality -/
private theorem exists_pos_nat_of_fixed {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    [IsGalois ℚ E] {x : ℝ} (hpos : 0 < x) (hxE : (x : ℂ) ∈ E) (hint : _root_.IsIntegral ℤ (x : ℂ))
    (hfix : ∀ σ : E ≃ₐ[ℚ] E, σ ⟨(x : ℂ), hxE⟩ = ⟨(x : ℂ), hxE⟩) :
    ∃ n : ℕ, 0 < n ∧ x = (n : ℝ) := by
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (⟨(x : ℂ), hxE⟩ : E)).mpr hfix
  have h1 := congrArg E.val hq; rw [AlgHom.commutes] at h1
  have hqC : (q : ℂ) = (x : ℂ) := by simpa [IntermediateField.coe_val] using h1
  let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_ratCast_iff (R := ℤ) (K := ℂ)).mp (hqC ▸ hint))
  have hreal : x = (z : ℝ) := Complex.ofReal_injective (by rw [← hqC, ← hz]; simp)
  have hzpos : (0 : ℤ) < z := by exact_mod_cast (hreal ▸ hpos)
  exact ⟨z.toNat, by omega, by rw [hreal]; exact_mod_cast (Int.toNat_of_nonneg hzpos.le).symm⟩
private theorem galois_frobeniusPerronDim_properties (hWI : IsWeaklyIntegral.{w} k C) :
    ∃ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E) (_ : IsGalois ℚ E)
      (dE : SimpleClasses C → E),
      (∀ S, (dE S : ℂ) = (frobeniusPerronDim.{w} k S.repr : ℂ)) ∧
      (∀ (σ : E ≃ₐ[ℚ] E) (S : SimpleClasses C),
        ((σ (dE S) : E) : ℂ) = (frobeniusPerronDim.{w} k S.repr : ℂ) ∨
        ((σ (dE S) : E) : ℂ) = -((frobeniusPerronDim.{w} k S.repr : ℂ))) ∧
      (∀ (σ : E ≃ₐ[ℚ] E) (S : SimpleClasses C), S.IsAdjoint → σ (dE S) = dE S) := by
  classical
  let d : SimpleClasses C → ℝ := fun S ↦ frobeniusPerronDim.{w} k S.repr
  let s : Set ℂ := Set.range fun S : SimpleClasses C ↦ (d S : ℂ)
  have _ : Finite s := (Set.finite_range _).to_subtype
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ s
  have _ : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨S, rfl⟩
    have h := SplitK0.isIntegral_ringHom_apply
      ((algebraMap ℝ ℂ).comp (SplitK0.frobeniusPerronChar.{w} k C)) (SplitK0.of S.repr)
    exact (by simpa only [RingHom.comp_apply, SplitK0.frobeniusPerronChar_of,
      Complex.coe_algebraMap, d] using h : _root_.IsIntegral ℤ (d S : ℂ)).tower_top
  let E : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ K ℂ
  have hE_fd : FiniteDimensional ℚ E := normalClosure.is_finiteDimensional ℚ K ℂ
  have _ : Normal ℚ E := ((Algebra.IsAlgebraic.of_finite ℚ K).isNormalClosure_normalClosure
    fun _ ↦ IsAlgClosed.splits _).normal
  have _ : Algebra.IsSeparable ℚ E := Algebra.IsSeparable.of_integral ℚ E
  have hE_gal : IsGalois ℚ E := ⟨⟩
  have hmemE (S : SimpleClasses C) : (d S : ℂ) ∈ E :=
    IntermediateField.le_normalClosure K (IntermediateField.subset_adjoin ℚ s ⟨S, rfl⟩)
  let dE : SimpleClasses C → E := fun S ↦ ⟨(d S : ℂ), hmemE S⟩
  have hmem_range (x : SplitK0.{w} C) :
      ((SplitK0.frobeniusPerronChar.{w} k C x : ℝ) : ℂ) ∈ E := by
    rw [← (SplitK0.simpleBasis C).sum_repr x, map_sum, Complex.ofReal_sum]
    refine sum_mem fun S _ ↦ ?_
    simp only [zsmul_eq_mul, map_mul, map_intCast, Complex.ofReal_mul, Complex.ofReal_intCast,
      SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of]
    exact mul_mem (intCast_mem E _) (hmemE S)
  let φ : SplitK0.{w} C →+* E :=
    { toFun := fun x ↦ ⟨((SplitK0.frobeniusPerronChar.{w} k C x : ℝ) : ℂ), hmem_range x⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hφ_of (S : SimpleClasses C) : φ (SplitK0.of S.repr) = dE S :=
    Subtype.ext (by simp [φ, dE, d])
  have hsigma : ∀ (σ : E ≃ₐ[ℚ] E),
      (∀ S : SimpleClasses C,
        ((σ (dE S) : E) : ℂ) = (d S : ℂ) ∨ ((σ (dE S) : E) : ℂ) = -(d S : ℂ)) ∧
      (∀ S : SimpleClasses C, S.IsAdjoint → σ (dE S) = dE S) := by
    intro σ
    let ψ : SplitK0.{w} C →+* ℂ := (E.val.toRingHom.comp σ.toRingHom).comp φ
    have hψ (S : SimpleClasses C) : ψ (SplitK0.simpleBasis C S) = ((σ (dE S) : E) : ℂ) := by
      simp [ψ, hφ_of]
    have hnorm_le (S : SimpleClasses C) : ‖((σ (dE S) : E) : ℂ)‖ ≤ d S := by
      rw [← hψ]; simpa only [d, SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of] using
        SplitK0.norm_ringHom_simpleBasis_le_frobeniusPerronChar.{w} k ψ S
    have hconj (S : SimpleClasses C) :
        starRingEnd ℂ ((σ (dE S) : E) : ℂ) = ((σ (dE S) : E) : ℂ) := by
      have hdE_dual : dE S.dual = dE S := Subtype.ext <| by
        simp [dE, d, frobeniusPerronDim_eq_of_iso k (SimpleClasses.dualReprIso S)]
      have h1 := SplitK0.ringHom_apply_simpleBasis_dual.{w} k ψ S
      rw [hψ S.dual, hψ S, hdE_dual] at h1; exact h1.symm
    obtain ⟨N, hN⟩ := hWI
    have hN' : (∑ S : SimpleClasses C, d S ^ 2 : ℝ) = (N : ℝ) := by
      simpa only [d, frobeniusPerronGlobalDim_def] using hN
    have hsumE : ∑ S : SimpleClasses C, dE S ^ 2 = (N : E) := Subtype.ext <| by
      push_cast; simpa [dE] using congrArg (Complex.ofReal : ℝ → ℂ) hN'
    have hsq (S : SimpleClasses C) :
        ((σ (dE S) : E) : ℂ) ^ 2 = ((‖((σ (dE S) : E) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : ((σ (dE S) : E) : ℂ) * starRingEnd ℂ ((σ (dE S) : E) : ℂ) =
          ((‖((σ (dE S) : E) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hconj S] at hmul; rw [sq, hmul]
    have hsum_norm : ∑ S : SimpleClasses C, ‖((σ (dE S) : E) : ℂ)‖ ^ 2 =
        ∑ S : SimpleClasses C, d S ^ 2 := by
      have h1 := congrArg E.val (congrArg σ hsumE)
      rw [map_sum, map_natCast, map_sum, map_natCast] at h1
      have h2 : ∑ S : SimpleClasses C, E.val (σ (dE S ^ 2)) =
          ∑ S : SimpleClasses C, ((‖((σ (dE S) : E) : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun S _ ↦ by rw [map_pow, map_pow]; exact hsq S
      exact Complex.ofReal_injective (by rw [hN']; simpa using h2.symm.trans h1)
    have hnorm_eq (S : SimpleClasses C) : ‖((σ (dE S) : E) : ℂ)‖ = d S :=
      (sq_eq_sq₀ (norm_nonneg _) (frobeniusPerronDim_pos_of_simple k S.repr).le).mp <|
        (Finset.sum_eq_sum_iff_of_le fun T _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hnorm_le T) 2).mp hsum_norm S (Finset.mem_univ S)
    refine ⟨fun S ↦ sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [hsq S, hnorm_eq S, Complex.ofReal_pow]), ?_⟩
    have hd_ne (S : SimpleClasses C) : (d S : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (frobeniusPerronDim_pos_of_simple k S.repr).ne'
    let ε : SimpleClasses C → ℂˣ := fun S ↦ Units.mk0 (((σ (dE S) : E) : ℂ) / (d S : ℂ))
      (div_ne_zero (by rw [← norm_ne_zero_iff, hnorm_eq S]; exact
        (frobeniusPerronDim_pos_of_simple k S.repr).ne') (hd_ne S))
    have hε_norm (S : SimpleClasses C) : ‖(ε S : ℂ)‖ = 1 := by
      simp only [ε, Units.val_mk0, norm_div, hnorm_eq S, Complex.norm_real]
      rw [Real.norm_of_nonneg (frobeniusPerronDim_pos_of_simple k S.repr).le,
        div_self (frobeniusPerronDim_pos_of_simple k S.repr).ne']
    have hε_mul : ∀ (S T U : SimpleClasses C) (f : U.repr ⟶ S.repr ⊗ T.repr),
        f ≠ 0 → ε U = ε S * ε T := fun S T U f hf ↦ by
      let finS := Finset.univ.filter (fun W : SimpleClasses C ↦ 0 < fusionCoeff k S T W)
      have hzero (W : SimpleClasses C) (hW : W ∉ finS) : fusionCoeff k S T W = 0 := by
        simp only [finS, Finset.mem_filter, Finset.mem_univ, true_and, Nat.pos_iff_ne_zero] at hW
        push Not at hW; exact hW
      have hK0 := congrArg ψ (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k S T)
      simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast, hψ] at hK0
      have hFP := congrArg (SplitK0.frobeniusPerronChar.{w} k C)
        (SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k S T)
      simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast,
        SplitK0.simpleBasis_apply, SplitK0.frobeniusPerronChar_of] at hFP
      have hsubL : ∑ W ∈ finS, (fusionCoeff k S T W : ℂ) * ((σ (dE W) : E) : ℂ) =
          ∑ W : SimpleClasses C, (fusionCoeff k S T W : ℂ) * ((σ (dE W) : E) : ℂ) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun W _ hW ↦ by simp [hzero W hW]
      have hψ_mul : ∑ W ∈ finS, (((fusionCoeff k S T W : ℝ) * d W : ℝ) : ℂ) * (ε W : ℂ) =
          (ε S * ε T : ℂ) * ∑ W ∈ finS, (((fusionCoeff k S T W : ℝ) * d W : ℝ) : ℂ) := by
        have hL1 : ∑ W ∈ finS, (((fusionCoeff k S T W : ℝ) * d W : ℝ) : ℂ) * (ε W : ℂ) =
            ∑ W : SimpleClasses C, (fusionCoeff k S T W : ℂ) * ((σ (dE W) : E) : ℂ) := by
          rw [← hsubL]; refine Finset.sum_congr rfl fun W _ ↦ ?_
          simp only [ε, Units.val_mk0, Complex.ofReal_mul, Complex.ofReal_natCast]
          rw [mul_assoc, mul_div_cancel₀ _ (hd_ne W)]
        have hR1 : ∑ W ∈ finS, (((fusionCoeff k S T W : ℝ) * d W : ℝ) : ℂ) =
            (d S : ℂ) * (d T : ℂ) := by
          have hR2 : ∑ W ∈ finS, (fusionCoeff k S T W : ℝ) * d W = d S * d T :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun W _ hW ↦ by
              simp [hzero W hW]).trans hFP.symm
          exact_mod_cast hR2
        rw [hL1, ← hK0, hR1]; simp only [ε, Units.val_mk0]; field_simp [hd_ne S, hd_ne T]
      exact Units.ext <| Complex.eq_of_sum_mul_eq_of_norm_eq_one (s := finS)
        (z := fun W ↦ (ε W : ℂ)) (d := fun W ↦ (fusionCoeff k S T W : ℝ) * d W)
        (μ₀ := (ε S : ℂ) * (ε T : ℂ)) (by rw [norm_mul, hε_norm S, hε_norm T, mul_one])
        (fun W hW ↦ mul_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hW).2)
          (frobeniusPerronDim_pos_of_simple k W.repr)) (fun W _ ↦ hε_norm W) hψ_mul U <| by
          simp only [finS, Finset.mem_filter, Finset.mem_univ, true_and,
            fusionCoeff_eq_finrank_hom k]; exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩
    intro S hS
    have hχS : ε S = 1 := by
      rw [← universalGradingGroup.lift_degree ε hε_mul S, hS.degree_eq_one, map_one]
    exact Subtype.ext ((div_eq_one_iff_eq (hd_ne S)).mp (congrArg Units.val hχS))
  exact ⟨E, hE_fd, hE_gal, dE, fun _ ↦ rfl, fun σ ↦ (hsigma σ).1, fun σ ↦ (hsigma σ).2⟩
/-- **Etingof–Nikshych–Ostrik quadratic integrality**: in a weakly integral fusion category, the
square of the Frobenius–Perron dimension of every simple object is a positive integer. -/
theorem exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral
    (hWI : IsWeaklyIntegral.{w} k C) (S : SimpleClasses C) :
    ∃ n : ℕ, 0 < n ∧ frobeniusPerronDim.{w} k S.repr ^ 2 = (n : ℝ) := by
  obtain ⟨E, hE_fd, hE_gal, dE, hdE, hpm, _⟩ := galois_frobeniusPerronDim_properties hWI
  let _ := hE_fd; let _ := hE_gal
  have hxE : ((frobeniusPerronDim.{w} k S.repr ^ 2 : ℝ) : ℂ) ∈ E := by
    rw [Complex.ofReal_pow, ← hdE S]; exact (dE S ^ 2).2
  have hfix : ∀ σ : E ≃ₐ[ℚ] E,
      σ ⟨((frobeniusPerronDim.{w} k S.repr ^ 2 : ℝ) : ℂ), hxE⟩ =
        ⟨((frobeniusPerronDim.{w} k S.repr ^ 2 : ℝ) : ℂ), hxE⟩ := fun σ ↦ by
    rw [show (⟨((frobeniusPerronDim.{w} k S.repr ^ 2 : ℝ) : ℂ), hxE⟩ : E) = dE S ^ 2 from
      Subtype.ext (by simp [hdE S])]
    apply Subtype.ext; rw [map_pow, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hdE S]
    rcases hpm σ S with h | h <;> simp [h]
  have hint : _root_.IsIntegral ℤ ((frobeniusPerronDim.{w} k S.repr ^ 2 : ℝ) : ℂ) := by
    have h1 := SplitK0.isIntegral_ringHom_apply
      ((algebraMap ℝ ℂ).comp (SplitK0.frobeniusPerronChar.{w} k C)) (SplitK0.of S.repr)
    simpa only [RingHom.comp_apply, SplitK0.frobeniusPerronChar_of,
      Complex.coe_algebraMap, Complex.ofReal_pow] using h1.pow 2
  exact exists_pos_nat_of_fixed (sq_pos_of_pos (frobeniusPerronDim_pos_of_simple k S.repr))
    hxE hint hfix
/-- **Etingof–Nikshych–Ostrik adjoint integrality**: in a weakly integral fusion category, every
adjoint simple object has positive integer Frobenius–Perron dimension. -/
theorem exists_nat_eq_frobeniusPerronDim_of_isAdjoint_of_isWeaklyIntegral
    (hWI : IsWeaklyIntegral.{w} k C) {S : SimpleClasses C} (hS : S.IsAdjoint) :
    ∃ n : ℕ, 0 < n ∧ frobeniusPerronDim.{w} k S.repr = (n : ℝ) := by
  obtain ⟨E, hE_fd, hE_gal, dE, hdE, _, hadj⟩ := galois_frobeniusPerronDim_properties hWI
  let _ := hE_fd; let _ := hE_gal
  have hxE : (frobeniusPerronDim.{w} k S.repr : ℂ) ∈ E := hdE S ▸ (dE S).2
  have hfix : ∀ σ : E ≃ₐ[ℚ] E,
      σ ⟨(frobeniusPerronDim.{w} k S.repr : ℂ), hxE⟩ =
        ⟨(frobeniusPerronDim.{w} k S.repr : ℂ), hxE⟩ := fun σ ↦ by
    rw [show (⟨(frobeniusPerronDim.{w} k S.repr : ℂ), hxE⟩ : E) = dE S from
      Subtype.ext (hdE S).symm]; exact hadj σ S hS
  have hint : _root_.IsIntegral ℤ (frobeniusPerronDim.{w} k S.repr : ℂ) := by
    have h1 := SplitK0.isIntegral_ringHom_apply
      ((algebraMap ℝ ℂ).comp (SplitK0.frobeniusPerronChar.{w} k C)) (SplitK0.of S.repr)
    simpa only [RingHom.comp_apply, SplitK0.frobeniusPerronChar_of, Complex.coe_algebraMap] using h1
  exact exists_pos_nat_of_fixed (frobeniusPerronDim_pos_of_simple k S.repr) hxE hint hfix
/-- The adjoint fusion subcategory of a weakly integral fusion category is integral. -/
theorem isIntegral_adjointSubcat_of_isWeaklyIntegral (hWI : IsWeaklyIntegral.{w} k C) :
    let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
    IsIntegral.{w} k (adjointSubcatProp C).FullSubcategory := by
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C); dsimp only; intro S
  obtain ⟨n, _, hn⟩ := exists_nat_eq_frobeniusPerronDim_of_isAdjoint_of_isWeaklyIntegral hWI <|
    (simpleSetObjProp_repr_iff _ _).mp (simpleClassesFullSubcategoryEquiv (adjointSubcatProp C) S).2
  refine ⟨n, ?_⟩
  rw [frobeniusPerronDim_fullSubcategory_eq (adjointSubcatProp C) k S.repr,
    frobeniusPerronDim_eq_of_iso k
      (simpleClassesFullSubcategoryEquivReprIso (adjointSubcatProp C) S).symm, hn]

end WeakIntegralityLemmas
end CategoryTheory
