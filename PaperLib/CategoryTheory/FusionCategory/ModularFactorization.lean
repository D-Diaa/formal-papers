module

public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.FusionCategory.MugerCentralizer
public import PaperLib.CategoryTheory.FusionCategory.PointedModular
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
import PaperLib.CategoryTheory.FusionCategory.EquivalenceInvariance
import PaperLib.CategoryTheory.ModularTensorExtension.NondegenerateModularity
import Mathlib.CategoryTheory.Linear.LinearFunctor
import TauCeti.Analysis.RCLike.Sum
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
import TauCeti.CategoryTheory.Monoidal.Pivotal.OfBalanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Existence
import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Semisimple.Monoidal

/-!
# Müger Factorization of Modular Fusion Categories

Müger's prime factorization theorem (`[Müg03, Theorem 4.2]`; `[DGNO10, Theorems 3.10 & 3.13]`)
for modular fusion categories and coprime pointed specializations.

## Main declarations

* `CategoryTheory.deligneTensorFunctorBraidedMugerCentralizer`,
  `CategoryTheory.isPivotal_deligneTensorFunctor_muger`,
  `CategoryTheory.finrank_hom_tensor_of_isModularCategory`,
  `CategoryTheory.finrank_hom_deligneTensorFunctor_simpleBox`,
  `CategoryTheory.instFaithful_deligneTensorFunctor_muger`,
  `CategoryTheory.instFull_deligneTensorFunctor_muger`,
  `CategoryTheory.instSimple_deligneTensorFunctor_muger_simpleBox`,
  `CategoryTheory.injective_classOf_deligneTensorFunctor_muger`.
* `CategoryTheory.mugerFactorizationEquivOfFpDimMulEq`,
  `CategoryTheory.isModularCategory_mugerCentralizer_of_fpDim_mul_eq`,
  `CategoryTheory.ribbonCategory_balancedOfBraidedPivotal_of_spherical`,
  `CategoryTheory.frobeniusPerronGlobalDim_mul_mugerCentralizer_eq`,
  `CategoryTheory.mugerFactorizationEquiv`, `CategoryTheory.isModularCategory_mugerCentralizer`.
* `CategoryTheory.frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroupProp_of_coprime`,
  `CategoryTheory.pointedMugerFactorizationEquivOfCoprime`,
  `CategoryTheory.isModularCategory_mugerCentralizer_pointedSubgroupProp_of_coprime`.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject Matrix ComplexConjugate

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### 1. Full, Faithful, and Simple-Preserving `deligneTensorFunctor` -/

section DeligneFactorizationFunctors

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [SphericalCategory C] [BraidedCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)]

/-- Braided structure on `deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι`. -/
@[instance_reducible]
def deligneTensorFunctorBraidedMugerCentralizer (P : ObjectProperty C) [IsFusionSubcategory P] :
    (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).Braided :=
  deligneTensorFunctorBraided (k := ℂ) P.ι (mugerCentralizerProp P).ι fun X Y ↦
    (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding X.obj Y.obj).mpr
      ((mugerCentralizerProp_iff P Y.obj).mp Y.property X.obj X.property)

omit [SphericalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)] in
/-- Pivotal preservation for `deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι`. -/
theorem isPivotal_deligneTensorFunctor_muger (P : ObjectProperty C) [IsFusionSubcategory P] :
    let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
    let _ := deligneTensorFunctorBraidedMugerCentralizer P
    (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).IsPivotal := by
  let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
  let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
  have _ : P.ι.IsPivotal := isPivotal_objectProperty_ι P
  have _ : (mugerCentralizerProp P).ι.IsPivotal :=
    isPivotal_objectProperty_ι (mugerCentralizerProp P)
  exact isPivotal_deligneTensorFunctor P.ι (mugerCentralizerProp P).ι fun X Y ↦
    (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding X.obj Y.obj).mpr
      ((mugerCentralizerProp_iff P Y.obj).mp Y.property X.obj X.property)

section ModularSubcategory

attribute [local instance] fullSubcategoryRigidCategory fullSubcategoryPivotalCategory
  fullSubcategorySphericalCategory

omit [MonoidalLinear ℂ C] [EssentiallySmall.{w} C] in
private lemma finrank_hom_of_fusionSubcategory_mugerCentralizer (P : ObjectProperty C)
    [IsFusionSubcategory P] [IsModularCategory ℂ P.FullSubcategory]
    {A B : C} (hA : P A) (hB : mugerCentralizerProp P B) :
    Module.finrank ℂ (A ⟶ B) =
      Module.finrank ℂ (A ⟶ 𝟙_ C) * Module.finrank ℂ (𝟙_ C ⟶ B) := by
  classical
  let P' := mugerCentralizerProp P
  obtain ⟨ι, hι, f, hf, _, ⟨eA⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples A
  obtain ⟨κ, hκ, g, hg, _, ⟨eB⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples B
  let _ := hι; let _ := hκ; let _ := hf; let _ := hg
  have hterm (i : ι) (j : κ) :
      Module.finrank ℂ (f i ⟶ g j) =
        Module.finrank ℂ (f i ⟶ 𝟙_ C) * Module.finrank ℂ (𝟙_ C ⟶ g j) := by
    have hPf : P (f i) :=
      have _ : Mono (biproduct.ι f i ≫ eA.inv) :=
        mono_of_ne_zero_from_simple (biproduct_ι_comp_inv_ne_zero eA i)
      P.prop_of_mono (biproduct.ι f i ≫ eA.inv) hA
    have hP'g : P' (g j) :=
      have _ : Mono (biproduct.ι g j ≫ eB.inv) :=
        mono_of_ne_zero_from_simple (biproduct_ι_comp_inv_ne_zero eB j)
      P'.prop_of_mono (biproduct.ι g j ≫ eB.inv) hB
    have hiff : Nonempty (f i ≅ g j) ↔ Nonempty (f i ≅ 𝟙_ C) ∧ Nonempty (𝟙_ C ≅ g j) := by
      refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨⟨e1⟩, ⟨e2⟩⟩ ↦ ⟨e1 ≪≫ e2⟩⟩
      have hP'f : P' (f i) := P'.prop_of_iso φ.symm hP'g
      let Z : P.FullSubcategory := ⟨f i, hPf⟩
      let _ : Simple Z := (simple_iff_simple_obj Z).2 (hf i)
      have hZ : ∀ W : P.FullSubcategory, (β_ Z W).hom ≫ (β_ W Z).hom = 𝟙 (Z ⊗ W) := fun W ↦
        ObjectProperty.hom_ext _ <|
          (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mp
            ((BraidedCategory.braidedCentralizes_comm W.obj Z.obj).mp
              ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mpr
                ((mugerCentralizerProp_iff P Z.obj).mp hP'f W.obj W.property)))
      obtain ⟨eZ⟩ := nonempty_iso_unit_of_isModularCategory_of_centralizes ℂ Z hZ
      exact ⟨⟨P.ι.mapIso eZ⟩, ⟨(P.ι.mapIso eZ).symm ≪≫ φ⟩⟩
    rw [finrank_hom_simple_simple, finrank_hom_simple_simple, finrank_hom_simple_simple]
    by_cases h1 : Nonempty (f i ≅ 𝟙_ C) <;> by_cases h2 : Nonempty (𝟙_ C ≅ g j) <;>
      simp [hiff, h1, h2]
  rw [(Linear.homCongr ℂ eA eB).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr ℂ eA (Iso.refl (𝟙_ C))).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) eB).finrank_eq, TauCeti.finrank_homTo_biproduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [TauCeti.finrank_homTo_biproduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j

omit [EssentiallySmall.{w} C] in
/-- When `P.FullSubcategory` is modular, Hom spaces between tensor products `X₁ ⊗ Y₁` and
`X₂ ⊗ Y₂` of simple objects `X₁, X₂ ∈ P` and `Y₁, Y₂ ∈ P'` split multiplicatively. -/
theorem finrank_hom_tensor_of_isModularCategory (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsModularCategory ℂ P.FullSubcategory]
    (X₁ X₂ : P.FullSubcategory) [Simple X₁] [Simple X₂]
    (Y₁ Y₂ : (mugerCentralizerProp P).FullSubcategory) [Simple Y₁] [Simple Y₂]
    [Decidable (Nonempty (X₁ ≅ X₂))] [Decidable (Nonempty (Y₁ ≅ Y₂))] :
    Module.finrank ℂ (X₁.obj ⊗ Y₁.obj ⟶ X₂.obj ⊗ Y₂.obj) =
      (if Nonempty (X₁ ≅ X₂) then 1 else 0) * (if Nonempty (Y₁ ≅ Y₂) then 1 else 0) := by
  classical
  have _ : Simple X₁.obj := (simple_iff_simple_obj X₁).1 inferInstance
  have _ : Simple X₂.obj := (simple_iff_simple_obj X₂).1 inferInstance
  have _ : Simple Y₁.obj := (simple_iff_simple_obj Y₁).1 inferInstance
  have _ : Simple Y₂.obj := (simple_iff_simple_obj Y₂).1 inferInstance
  let eTot := (TauCeti.tensorRightHomLinearEquiv ℂ X₁.obj Y₁.obj Y₁.objᘁ (X₂.obj ⊗ Y₂.obj)).trans
    ((Linear.homCongr ℂ (Iso.refl X₁.obj) (α_ X₂.obj Y₂.obj Y₁.objᘁ)).trans
      (TauCeti.tensorLeftHomLinearEquiv ℂ X₁.obj X₂.obj X₂.objᘁ (Y₂.obj ⊗ Y₁.objᘁ)).symm)
  have hPA : P (X₂.objᘁ ⊗ X₁.obj) :=
    P.prop_tensor (IsFusionSubcategory.rightDual X₂.property) X₁.property
  have hP'B : mugerCentralizerProp P (Y₂.obj ⊗ Y₁.objᘁ) :=
    (mugerCentralizerProp P).prop_tensor Y₂.property (IsFusionSubcategory.rightDual Y₁.property)
  rw [eTot.finrank_eq, finrank_hom_of_fusionSubcategory_mugerCentralizer P hPA hP'B]
  let eL := (TauCeti.tensorLeftHomLinearEquiv ℂ X₁.obj X₂.obj X₂.objᘁ (𝟙_ C)).trans
    (Linear.homCongr ℂ (Iso.refl X₁.obj) (ρ_ X₂.obj))
  let eR := ((TauCeti.tensorRightHomLinearEquiv ℂ (𝟙_ C) Y₁.obj Y₁.objᘁ Y₂.obj).symm).trans
    (Linear.homCongr ℂ (λ_ Y₁.obj) (Iso.refl Y₂.obj))
  rw [eL.finrank_eq, eR.finrank_eq, finrank_hom_simple_simple, finrank_hom_simple_simple]
  have hX : Nonempty (X₁.obj ≅ X₂.obj) ↔ Nonempty (X₁ ≅ X₂) :=
    ⟨fun ⟨i⟩ ↦ ⟨P.isoMk i⟩, fun ⟨i⟩ ↦ ⟨P.ι.mapIso i⟩⟩
  have hY : Nonempty (Y₁.obj ≅ Y₂.obj) ↔ Nonempty (Y₁ ≅ Y₂) :=
    ⟨fun ⟨i⟩ ↦ ⟨(mugerCentralizerProp P).isoMk i⟩,
      fun ⟨i⟩ ↦ ⟨(mugerCentralizerProp P).ι.mapIso i⟩⟩
  by_cases h1 : Nonempty (X₁ ≅ X₂) <;> by_cases h2 : Nonempty (Y₁ ≅ Y₂) <;> simp [hX, hY, h1, h2]

omit [EssentiallySmall.{w} C] in
/-- Orthogonality of Hom spaces between images of simple-box objects under
`deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι`. -/
theorem finrank_hom_deligneTensorFunctor_simpleBox (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsModularCategory ℂ P.FullSubcategory]
    [DecidableEq (SimpleClasses P.FullSubcategory)]
    [DecidableEq (SimpleClasses (mugerCentralizerProp P).FullSubcategory)]
    (S₁ S₂ : SimpleClasses P.FullSubcategory)
    (T₁ T₂ : SimpleClasses (mugerCentralizerProp P).FullSubcategory) :
    Module.finrank ℂ
        ((deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).obj
            (deligneBox ℂ S₁.repr T₁.repr) ⟶
          (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).obj
            (deligneBox ℂ S₂.repr T₂.repr)) =
      if S₁ = S₂ ∧ T₁ = T₂ then 1 else 0 := by
  classical
  let i₁ := deligneTensorFunctorObjBoxIso (k := ℂ) P.ι (mugerCentralizerProp P).ι S₁.repr T₁.repr
  let i₂ := deligneTensorFunctorObjBoxIso (k := ℂ) P.ι (mugerCentralizerProp P).ι S₂.repr T₂.repr
  rw [(Linear.homCongr ℂ i₁ i₂).finrank_eq]
  change Module.finrank ℂ (S₁.repr.obj ⊗ T₁.repr.obj ⟶ S₂.repr.obj ⊗ T₂.repr.obj) = _
  rw [finrank_hom_tensor_of_isModularCategory P S₁.repr S₂.repr T₁.repr T₂.repr,
    ← SimpleClasses.eq_iff_nonempty_iso, ← SimpleClasses.eq_iff_nonempty_iso]
  by_cases hS : S₁ = S₂ <;> by_cases hT : T₁ = T₂ <;> simp [hS, hT]

omit [EssentiallySmall.{w} C] in
private lemma deligneTensorFunctor_map_injective_simpleBox
    (P : ObjectProperty C) [IsFusionSubcategory P] [IsModularCategory ℂ P.FullSubcategory]
    (S₁ S₂ : SimpleClasses P.FullSubcategory)
    (T₁ T₂ : SimpleClasses (mugerCentralizerProp P).FullSubcategory) :
    Function.Injective ((deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).map
      (X := deligneBox ℂ S₁.repr T₁.repr) (Y := deligneBox ℂ S₂.repr T₂.repr)) := by
  classical
  let F := deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι
  let U₁ := deligneBox ℂ S₁.repr T₁.repr; let U₂ := deligneBox ℂ S₂.repr T₂.repr
  change Function.Injective (F.mapLinearMap ℂ (X := U₁) (Y := U₂))
  by_cases h : S₁ = S₂ ∧ T₁ = T₂
  · rcases h with ⟨rfl, rfl⟩
    have hdom : Module.finrank ℂ (U₁ ⟶ U₁) = 1 := by rw [finrank_hom_simpleBox]; simp
    have hcod : Module.finrank ℂ (F.obj U₁ ⟶ F.obj U₁) = 1 := by
      rw [finrank_hom_deligneTensorFunctor_simpleBox]; simp
    rw [← LinearMap.ker_eq_bot]
    by_contra hbot
    have htop : LinearMap.ker (F.mapLinearMap ℂ (X := U₁) (Y := U₁)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
        rw [hdom]; exact Nat.pos_of_ne_zero fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
    have hid0 : F.map (𝟙 U₁) = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
    rw [Functor.map_id] at hid0
    have _ : Subsingleton (F.obj U₁ ⟶ F.obj U₁) :=
      ⟨fun f g ↦ by rw [← Category.id_comp f, ← Category.id_comp g, hid0, zero_comp, zero_comp]⟩
    have h0 : Module.finrank ℂ (F.obj U₁ ⟶ F.obj U₁) = 0 := Module.finrank_zero_of_subsingleton
    omega
  · have hdom : Module.finrank ℂ (U₁ ⟶ U₂) = 0 := by
      rw [finrank_hom_simpleBox]; split_ifs with h12; exacts [False.elim (h h12), rfl]
    have _ : Subsingleton (U₁ ⟶ U₂) := (Module.finrank_zero_iff (R := ℂ)).mp hdom
    exact fun _ _ _ ↦ Subsingleton.elim _ _

omit [EssentiallySmall.{w} C] in
private lemma finrank_hom_deligneTensorFunctor_eq (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsModularCategory ℂ P.FullSubcategory]
    (M N : DeligneProd ℂ P.FullSubcategory (mugerCentralizerProp P).FullSubcategory) :
    Module.finrank ℂ
        ((deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).obj M ⟶
          (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).obj N) =
      Module.finrank ℂ (M ⟶ N) := by
  classical
  let F := deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι
  obtain ⟨ι, hι, p, ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox ℂ M
  obtain ⟨κ, hκ, q, ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox ℂ N
  let _ := hι; let _ := hκ
  let fM := fun a ↦ deligneBox ℂ (p a).1.repr (p a).2.repr
  let fN := fun b ↦ deligneBox ℂ (q b).1.repr (q b).2.repr
  rw [(Linear.homCongr ℂ (F.mapIso eM ≪≫ F.mapBiproduct fM)
      (F.mapIso eN ≪≫ F.mapBiproduct fN)).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr ℂ eM eN).finrank_eq, TauCeti.finrank_hom_biproduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TauCeti.finrank_homTo_biproduct, TauCeti.finrank_homTo_biproduct]
  exact Finset.sum_congr rfl fun b _ ↦ by
    change Module.finrank ℂ (F.obj (fM a) ⟶ F.obj (fN b)) = Module.finrank ℂ (fM a ⟶ fN b)
    rw [finrank_hom_deligneTensorFunctor_simpleBox, finrank_hom_simpleBox]

/-- When `P.FullSubcategory` is modular,
`deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι` is faithful. -/
instance instFaithful_deligneTensorFunctor_muger (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsModularCategory ℂ P.FullSubcategory] :
    (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).Faithful where
  map_injective {M N} g₁ g₂ hg := by
    obtain ⟨ι, hι, p, ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox ℂ M
    obtain ⟨κ, hκ, q, ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox ℂ N
    let _ := hι; let _ := hκ
    rw [← cancel_epi eM.inv, ← cancel_mono eN.hom]
    refine biproduct.hom_ext' _ _ fun a ↦ biproduct.hom_ext _ _ fun b ↦ ?_
    apply deligneTensorFunctor_map_injective_simpleBox P (p a).1 (q b).1 (p a).2 (q b).2
    simp only [Functor.map_comp, hg]

/-- When `P.FullSubcategory` is modular,
`deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι` is full. -/
instance instFull_deligneTensorFunctor_muger (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsModularCategory ℂ P.FullSubcategory] :
    (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).Full where
  map_surjective {M N} :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).mapLinearMap ℂ
        (X := M) (Y := N))
      (finrank_hom_deligneTensorFunctor_eq P M N).symm).mp
      (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).map_injective

/-- When `P.FullSubcategory` is modular, the image under
`deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι` of every simple-box object
`deligneBox ℂ S T` is simple in `C`. -/
instance instSimple_deligneTensorFunctor_muger_simpleBox (P : ObjectProperty C)
    [IsFusionSubcategory P] [IsModularCategory ℂ P.FullSubcategory]
    (S : P.FullSubcategory) (T : (mugerCentralizerProp P).FullSubcategory)
    [Simple S] [Simple T] :
    Simple ((deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).obj
      (deligneBox ℂ S T)) := by
  classical
  let F := deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι
  let U := F.obj (deligneBox ℂ S T)
  have h1 : Module.finrank ℂ (U ⟶ U) = 1 := by
    let eBox := F.mapIso (deligneBoxIso ℂ
      (SimpleClasses.classOfReprIso S).symm (SimpleClasses.classOfReprIso T).symm)
    rw [(Linear.homCongr ℂ eBox eBox).finrank_eq, finrank_hom_deligneTensorFunctor_simpleBox]; simp
  obtain ⟨ι, hι, f, hf, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples U
  let _ := hι; let _ := hf
  have hcard : Fintype.card ι = 1 := by
    have hsum : ∑ i : ι, ∑ j : ι, Module.finrank ℂ (f i ⟶ f j) = 1 := by
      rw [← h1, (Linear.homCongr ℂ e e).finrank_eq, TauCeti.finrank_hom_biproduct]
      exact Finset.sum_congr rfl fun i _ ↦ (TauCeti.finrank_homTo_biproduct ℂ f (f i)).symm
    have hge : Fintype.card ι ≤ ∑ i : ι, ∑ j : ι, Module.finrank ℂ (f i ⟶ f j) := by
      rw [show Fintype.card ι = ∑ _ : ι, 1 by simp]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hself : Module.finrank ℂ (f i ⟶ f i) = 1 := by rw [finrank_hom_simple_simple]; simp
      rw [← hself]
      exact Finset.single_le_sum (f := fun j ↦ Module.finrank ℂ (f i ⟶ f j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hpos : 0 < Fintype.card ι := by
      by_contra h0
      rw [Nat.not_lt, Nat.le_zero, Fintype.card_eq_zero_iff] at h0
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum; omega
    omega
  let _ : Unique ι := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  exact Simple.of_iso (e ≪≫ biproductUniqueIso f)

omit [EssentiallySmall.{w} C] in
/-- Injectivity of `(S, T) ↦ [S.repr ⊗ T.repr]` on simple isomorphism classes when
`P.FullSubcategory` is modular. -/
theorem injective_classOf_deligneTensorFunctor_muger (P : ObjectProperty C)
    [IsFusionSubcategory P] [IsModularCategory ℂ P.FullSubcategory] :
    Function.Injective (fun p :
        SimpleClasses P.FullSubcategory × SimpleClasses (mugerCentralizerProp P).FullSubcategory ↦
      SimpleClasses.classOf ((deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).obj
        (deligneBox ℂ p.1.repr p.2.repr))) := by
  classical
  let F := deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι
  rintro ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ hEq
  dsimp only at hEq
  obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hEq
  have h1 : Module.finrank ℂ
      (F.obj (deligneBox ℂ S₁.repr T₁.repr) ⟶ F.obj (deligneBox ℂ S₂.repr T₂.repr)) = 1 := by
    rw [(Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq, finrank_hom_simple_simple]; simp
  rw [finrank_hom_deligneTensorFunctor_simpleBox] at h1
  split_ifs at h1 with h12
  exact Prod.ext h12.1 h12.2

end ModularSubcategory

end DeligneFactorizationFunctors

/-! ### 4. Müger Factorization Equivalence and Centralizer Modularity (under Dimension Match) -/

section MugerFactorizationConditional

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [SphericalCategory C] [BraidedCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)]

/-- Essential surjectivity of `deligneTensorFunctor P.ι (mugerCentralizerProp P).ι` when `P` is
modular and `FPdim(P) * FPdim(P') = FPdim(C)`. -/
theorem essSurj_deligneTensorFunctor_of_fpDim_mul_eq (P : ObjectProperty C)
    [IsFusionSubcategory P]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).EssSurj := by
  classical
  let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
  let _ := fullSubcategorySphericalCategory P
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
  let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
  let _ := fullSubcategorySphericalCategory (mugerCentralizerProp P)
  let _ : IsModularCategory ℂ P.FullSubcategory := hModP
  let P' := mugerCentralizerProp P; let F := deligneTensorFunctor (k := ℂ) P.ι P'.ι
  let emb : SimpleClasses P.FullSubcategory × SimpleClasses P'.FullSubcategory →
      SimpleClasses C :=
    fun p ↦ SimpleClasses.classOf (F.obj (deligneBox ℂ p.1.repr p.2.repr))
  have hinj : Function.Injective emb := injective_classOf_deligneTensorFunctor_muger P
  have hfp_emb (p : SimpleClasses P.FullSubcategory × SimpleClasses P'.FullSubcategory) :
      frobeniusPerronDim.{w} ℂ (emb p).repr =
        frobeniusPerronDim.{w} ℂ p.1.repr * frobeniusPerronDim.{w} ℂ p.2.repr := by
    dsimp only [emb]
    rw [frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _),
      frobeniusPerronDim_eq_of_iso ℂ (deligneTensorFunctorObjBoxIso (k := ℂ) P.ι P'.ι _ _),
      frobeniusPerronDim_tensorObj, frobeniusPerronDim_fullSubcategory_eq P ℂ p.1.repr,
      frobeniusPerronDim_fullSubcategory_eq P' ℂ p.2.repr]; rfl
  have hsum_img :
      ∑ U ∈ Finset.univ.image emb, frobeniusPerronDim.{w} ℂ U.repr ^ 2 =
        ∑ U : SimpleClasses C, frobeniusPerronDim.{w} ℂ U.repr ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_prod_type]
    simp_rw [hfp_emb, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← frobeniusPerronGlobalDim_def]
    exact hdim
  have hsum_sdiff :
      ∑ U ∈ Finset.univ \ Finset.univ.image emb, frobeniusPerronDim.{w} ℂ U.repr ^ 2 = 0 := by
    have hs := (Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image emb))
      (f := fun U : SimpleClasses C ↦ frobeniusPerronDim.{w} ℂ U.repr ^ 2)).symm
    linarith
  have hsurj : Function.Surjective emb := fun U ↦ by
    by_contra hU
    have hmem : U ∈ Finset.univ \ Finset.univ.image emb :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ U, by simpa [Finset.mem_image] using hU⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun V _ ↦ sq_nonneg _).mp hsum_sdiff U hmem
    have hpos : 0 < frobeniusPerronDim.{w} ℂ U.repr ^ 2 :=
      sq_pos_of_pos (frobeniusPerronDim_pos_of_simple ℂ U.repr)
    linarith
  refine ⟨fun X ↦ ?_⟩
  obtain ⟨ι, hι, g, hg, _, ⟨eX⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hg
  have hex (i : ι) : ∃ p : SimpleClasses P.FullSubcategory × SimpleClasses P'.FullSubcategory,
      Nonempty (F.obj (deligneBox ℂ p.1.repr p.2.repr) ≅ g i) := by
    obtain ⟨p, hp⟩ := hsurj (SimpleClasses.classOf (g i))
    exact ⟨p, (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hp⟩
  choose p hp using hex
  let fM : ι → DeligneProd ℂ P.FullSubcategory P'.FullSubcategory :=
    fun i ↦ deligneBox ℂ (p i).1.repr (p i).2.repr
  exact ⟨⨁ fM, ⟨F.mapBiproduct fM ≪≫ biproduct.mapIso (fun i ↦ (hp i).some) ≪≫ eX.symm⟩⟩

/-- **Müger factorization equivalence (conditional on global dimension match)**: if `P` is a
modular fusion subcategory of `C` and `FPdim(P) * FPdim(P') = FPdim(C)`, then
`deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι` induces a braided pivotal
`ℂ`-linear strong monoidal equivalence `DeligneProd ℂ P.FullSubcategory P'.FullSubcategory ≌ C`. -/
@[expose] def mugerFactorizationEquivOfFpDimMulEq (P : ObjectProperty C) [IsFusionSubcategory P]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    DeligneProd ℂ P.FullSubcategory (mugerCentralizerProp P).FullSubcategory ≌ C :=
  let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
  let _ := fullSubcategorySphericalCategory P
  let _ : IsModularCategory ℂ P.FullSubcategory := hModP
  let _ : (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).EssSurj :=
    essSurj_deligneTensorFunctor_of_fpDim_mul_eq P hModP hdim
  let _ : (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).IsEquivalence := { }
  (deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι).asEquivalence

/-- The forward functor of `mugerFactorizationEquivOfFpDimMulEq` is
`deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι`. -/
@[simp]
theorem mugerFactorizationEquivOfFpDimMulEq_functor (P : ObjectProperty C)
    [IsFusionSubcategory P]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    (mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor =
      deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι := by rfl

/-- Additivity of `(mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor`. -/
instance instAdditive_mugerFactorizationEquivOfFpDimMulEq (P : ObjectProperty C)
    [IsFusionSubcategory P]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    (mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor.Additive := by
  rw [mugerFactorizationEquivOfFpDimMulEq_functor]; infer_instance

/-- `ℂ`-linearity of `(mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor`. -/
instance instLinear_mugerFactorizationEquivOfFpDimMulEq (P : ObjectProperty C)
    [IsFusionSubcategory P]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    Functor.Linear ℂ (mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor := by
  rw [mugerFactorizationEquivOfFpDimMulEq_functor]; infer_instance

/-- Braided strong monoidal structure on
`(mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor`. -/
instance instBraidedMugerFactorizationEquivOfFpDimMulEq (P : ObjectProperty C)
    [IsFusionSubcategory P]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    (mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor.Braided :=
  deligneTensorFunctorBraidedMugerCentralizer P

/-- Pivotal preservation for `(mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor`. -/
instance instIsPivotal_mugerFactorizationEquivOfFpDimMulEq (P : ObjectProperty C)
    [IsFusionSubcategory P]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
    (mugerFactorizationEquivOfFpDimMulEq P hModP hdim).functor.IsPivotal :=
  isPivotal_deligneTensorFunctor_muger P

/-- **Modularity of the Müger centralizer (conditional on global dimension match)**: if `C` and
`P.FullSubcategory` are modular and `FPdim(P) * FPdim(P') = FPdim(C)`, then
`(mugerCentralizerProp P).FullSubcategory` is modular. -/
theorem isModularCategory_mugerCentralizer_of_fpDim_mul_eq
    (P : ObjectProperty C) [IsFusionSubcategory P] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hdim : let _ := fullSubcategoryRigidCategory P
      let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
          frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
        frobeniusPerronGlobalDim.{w} ℂ C) :
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
    IsModularCategory ℂ (mugerCentralizerProp P).FullSubcategory := by
  let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
  let _ := fullSubcategorySphericalCategory P
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
  let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
  let _ := fullSubcategorySphericalCategory (mugerCentralizerProp P)
  have hModProd : IsModularCategory ℂ
      (DeligneProd ℂ P.FullSubcategory (mugerCentralizerProp P).FullSubcategory) :=
    (isModularCategory_iff_of_equivalence ℂ
      (mugerFactorizationEquivOfFpDimMulEq P hModP hdim)).mpr inferInstance
  exact ((isModularCategory_deligneProd_iff ℂ).mp hModProd).2

end MugerFactorizationConditional

/-! ### 5. General Dimension Factorization and Unconditional Müger Factorization -/

section MateLinearHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

private lemma rightAdjointMate_smul {X Y : C} [HasRightDual X] [HasRightDual Y]
    (r : ℂ) (f : X ⟶ Y) : (r • f)ᘁ = r • fᘁ := by
  refine ExactPairing.rightHom_ext (X := X) ?_
  rw [rightAdjointMate_comp_evaluation, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp,
    rightAdjointMate_comp_evaluation]

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
private lemma rightAdjointMate_sum {ι : Type*} {X Y : C} [HasRightDual X] [HasRightDual Y]
    (s : Finset ι) (f : ι → (X ⟶ Y)) : (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ := by
  classical
  induction s using Finset.induction with
  | empty => simp [rightAdjointMate_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rightAdjointMate_add, ih]

private lemma leftMate_smul {X X' Y Y' : C} (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (r : ℂ) (f : X ⟶ Y) : leftMate pX pY (r • f) = r • leftMate pX pY f := by
  refine ExactPairing.leftDualHom_ext (Y := X) ?_
  rw [leftMate_comp_evaluation, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.smul_comp, leftMate_comp_evaluation]

end MateLinearHelpers

section GeneralDimensionFactorization

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]

/-- Every complex spherical braided fusion category is ribbon with respect to the canonical
balanced twist `balancedOfBraidedPivotal C`. -/
theorem ribbonCategory_balancedOfBraidedPivotal_of_spherical :
    let _ := balancedOfBraidedPivotal C
    RibbonCategory C := by
  let B := balancedOfBraidedPivotal C
  let _ := B
  refine ⟨fun X ↦ ?_⟩
  have hsimple (S : C) [Simple S] : B.twist.hom.app Sᘁ = (B.twist.hom.app S)ᘁ := by
    let fS : S ⟶ S := B.twist.hom.app S
    let fSd : Sᘁ ⟶ Sᘁ := B.twist.hom.app Sᘁ
    let c : ℂ := endAlgEquivOfSimple ℂ S (End.of fS)
    let d : ℂ := endAlgEquivOfSimple ℂ Sᘁ (End.of fSd)
    have hc : fS = c • 𝟙 S := (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of fS)).symm
    have hd : fSd = d • 𝟙 Sᘁ := (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of fSd)).symm
    have htr := @TauCeti.leftTrace_twist_comp C _ _ _ _ B S (𝟙 S)
    rw [pivotalOfBalanced_balancedOfBraidedPivotal] at htr
    change leftTrace (fS ≫ 𝟙 S) = rightTrace (leftMate (inferInstance : ExactPairing S Sᘁ)
      (inferInstance : ExactPairing S Sᘁ) fSd ≫ 𝟙 S) at htr
    simp only [hc, hd, leftMate_smul, leftMate_id, Category.comp_id,
      leftTrace_smul, rightTrace_smul, leftTrace_id, rightTrace_id, ← leftDim_eq_rightDim S] at htr
    have hcd : c = d := smul_left_injective ℂ (TauCeti.leftDim_ne_zero_of_simple (k := ℂ) S) htr
    change fSd = fSᘁ
    rw [hd, hc, rightAdjointMate_smul, rightAdjointMate_id, hcd]
  obtain ⟨ι, hι, f, hf, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι; let _ := hf
  let p (i : ι) : X ⟶ f i := e.hom ≫ biproduct.π f i
  let q (i : ι) : f i ⟶ X := biproduct.ι f i ≫ e.inv
  have htot : ∑ i : ι, p i ≫ q i = 𝟙 X := calc
    ∑ i : ι, p i ≫ q i = e.hom ≫ (∑ i : ι, biproduct.π f i ≫ biproduct.ι f i) ≫ e.inv := by
      simp only [p, q, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]
  have htotMate : ∑ i : ι, (q i)ᘁ ≫ (p i)ᘁ = 𝟙 Xᘁ := calc
    ∑ i : ι, (q i)ᘁ ≫ (p i)ᘁ = ∑ i : ι, (p i ≫ q i)ᘁ :=
      Finset.sum_congr rfl fun i _ ↦ comp_rightAdjointMate.symm
    _ = (∑ i : ι, p i ≫ q i)ᘁ := (rightAdjointMate_sum _ _).symm
    _ = 𝟙 Xᘁ := by rw [htot, rightAdjointMate_id]
  let tX : X ⟶ X := B.twist.hom.app X
  let tXd : Xᘁ ⟶ Xᘁ := B.twist.hom.app Xᘁ
  change tXd = tXᘁ
  calc tXd = tXd ≫ ∑ i : ι, (q i)ᘁ ≫ (p i)ᘁ := by rw [htotMate, Category.comp_id]
    _ = ∑ i : ι, (tXd ≫ (q i)ᘁ) ≫ (p i)ᘁ := by simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ i : ι, ((q i)ᘁ ≫ B.twist.hom.app (f i)ᘁ) ≫ (p i)ᘁ :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hnat := B.twist.hom.naturality ((q i)ᘁ)
            dsimp only [Functor.id_map, Functor.id_obj] at hnat
            change (tXd ≫ (q i)ᘁ) ≫ (p i)ᘁ = _
            rw [← hnat]
    _ = ∑ i : ι, ((q i)ᘁ ≫ (B.twist.hom.app (f i))ᘁ) ≫ (p i)ᘁ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hsimple (f i)]
    _ = ∑ i : ι, (B.twist.hom.app (f i) ≫ q i)ᘁ ≫ (p i)ᘁ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← comp_rightAdjointMate]
    _ = ∑ i : ι, (q i ≫ tX)ᘁ ≫ (p i)ᘁ :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hnat := B.twist.hom.naturality (q i)
            dsimp only [Functor.id_map, Functor.id_obj] at hnat
            change _ = ((q i ≫ tX)ᘁ) ≫ (p i)ᘁ
            rw [hnat]
    _ = tXᘁ ≫ ∑ i : ι, (q i)ᘁ ≫ (p i)ᘁ := by
          simp only [comp_rightAdjointMate, Category.assoc, Preadditive.comp_sum]
    _ = tXᘁ := by rw [htotMate, Category.comp_id]

variable [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]

/-- **Müger centralizer dimension factorization** (`[DGNO10, Theorem 3.10]`): in any complex
pseudo-unitary modular category `C`, every fusion subcategory `P` satisfies
`FPdim(P) * FPdim(P') = FPdim(C)`. -/
theorem frobeniusPerronGlobalDim_mul_mugerCentralizer_eq
    (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C] :
    let _ := fullSubcategoryRigidCategory P
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory *
        frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory =
      frobeniusPerronGlobalDim.{w} ℂ C := by
  classical
  let _ := fullSubcategoryRigidCategory P
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
  dsimp only
  have hMuger : ∀ (Z : C) [Simple Z],
      (∀ Y : C, (β_ Z Y).hom ≫ (β_ Y Z).hom = 𝟙 (Z ⊗ Y)) → Nonempty (Z ≅ 𝟙_ C) := fun Z _ hZ ↦
    nonempty_iso_unit_of_isModularCategory_of_centralizes ℂ Z hZ
  obtain ⟨P_pos, ⟨hpos, hSph⟩, -⟩ := IsPseudoUnitary.existsUnique_pivotalCategory.{w} (C := C)
  let _ := P_pos; let _ := hSph; let B_pos := balancedOfBraidedPivotal C; let _ := B_pos
  have _ : RibbonCategory C := ribbonCategory_balancedOfBraidedPivotal_of_spherical
  obtain ⟨n, M, ⟨e, hR⟩, hG⟩ :=
    exists_modularFusionRing_of_trivialMugerCenter (C := C) hpos hMuger
  let P' := mugerCentralizerProp P
  let J := Finset.univ.filter fun i : Fin (n + 1) ↦ P (e i).repr
  let K := Finset.univ.filter fun i : Fin (n + 1) ↦ P' (e i).repr
  have he_dual (i : Fin (n + 1)) : e (M.dual i) = (e i).dual := by
    have hf1 : M.fusion i (M.dual i) M.unit = 1 := by simpa using M.fusion_dual i (M.dual i)
    rw [← hR.map_fusion, hR.map_unit, ← SimpleClasses.classOf_repr (e (M.dual i)),
      ← fusionCoeff_eq_simpleMultiplicities ℂ, SimpleClasses.classOf_repr,
      fusionCoeff_classOf_unit] at hf1
    by_cases h : e i = (e (M.dual i)).dual
    · rw [h, SimpleClasses.dual_dual]
    · simp [h] at hf1
  have hJ_dual {a : Fin (n + 1)} (ha : a ∈ J) : M.dual a ∈ J := by
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he_dual]
    exact P.prop_of_iso (SimpleClasses.dualReprIso (e a)).symm
      (IsFusionSubcategory.rightDual ha.2)
  have hJ_mul {a b k : Fin (n + 1)} (ha : a ∈ J) (hb : b ∈ J) (hk : M.fusion a b k ≠ 0) :
      k ∈ J := by
    rw [Finset.mem_filter] at ha hb ⊢
    have hmult : simpleMultiplicities ((e a).repr ⊗ (e b).repr) (e k) ≠ 0 := by
      rw [hR.map_fusion]; exact hk
    have hPten : P ((e a).repr ⊗ (e b).repr) := P.prop_tensor ha.2 hb.2
    rw [IsFusionSubcategory.eq_simpleSetObjProp P] at hPten
    exact ⟨Finset.mem_univ _, hPten (e k) hmult⟩
  have hfusion_dual (a b k : Fin (n + 1)) : M.fusion a b k = M.fusion (M.dual a) k b := by
    rw [← hR.map_fusion, ← hR.map_fusion, he_dual, ← SimpleClasses.classOf_repr (e k),
      ← SimpleClasses.classOf_repr (e b), ← fusionCoeff_eq_simpleMultiplicities ℂ,
      ← fusionCoeff_eq_simpleMultiplicities ℂ, SimpleClasses.classOf_repr,
      SimpleClasses.classOf_repr, fusionCoeff_dual_left ℂ]
  have hqdim_eq (i : Fin (n + 1)) : M.qdim i = frobeniusPerronDim.{w} ℂ (e i).repr :=
    Complex.ofReal_injective <| (hR.map_qdim i).symm.trans <|
      (endAlgEquivOfSimple_apply_eq_iff (k := ℂ) (End.of (quantumDim (e i).repr)) _).mpr <| by
        rw [quantumDim_eq_leftDim, hpos (e i).repr]
  have hFP_sub (Q : ObjectProperty C) [IsFusionSubcategory Q]
      [DecidablePred fun i : Fin (n + 1) ↦ Q (e i).repr] :
      let _ := fullSubcategoryRigidCategory Q
      ∑ i ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ Q (e i).repr, M.qdim i ^ 2 =
        frobeniusPerronGlobalDim.{w} ℂ Q.FullSubcategory := by
    let _ := fullSubcategoryRigidCategory Q; dsimp only
    rw [frobeniusPerronGlobalDim_fullSubcategory Q ℂ]
    simp_rw [Finset.sum_filter]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp [hqdim_eq a]
  have hFP_J : ∑ a ∈ J, M.qdim a ^ 2 = frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory :=
    hFP_sub P
  have hFP_K : ∑ y ∈ K, M.qdim y ^ 2 = frobeniusPerronGlobalDim.{w} ℂ P'.FullSubcategory :=
    hFP_sub P'
  let F (y : Fin (n + 1)) : ℂ := ∑ a ∈ J, (M.qdim a : ℂ) * M.sMatrix a y
  have hF_eig {a : Fin (n + 1)} (ha : a ∈ J) (y : Fin (n + 1)) :
      M.sMatrix a y * F y = (M.qdim a : ℂ) * (M.qdim y : ℂ) * F y := by
    calc M.sMatrix a y * F y
        = ∑ i ∈ J, (M.qdim i : ℂ) * (M.sMatrix a y * M.sMatrix i y) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ J, (M.qdim i : ℂ) *
            ((M.qdim y : ℂ) * ∑ k ∈ J, (M.fusion a i k : ℂ) * M.sMatrix k y) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [M.verlinde_character_law a i y]
          refine congrArg ((M.qdim i : ℂ) * ·) (congrArg ((M.qdim y : ℂ) * ·)
            (Finset.sum_subset (Finset.subset_univ J) fun k _ hk ↦ ?_).symm)
          have h0 : M.fusion a i k = 0 := by_contra fun hnz ↦ hk (hJ_mul ha hi hnz)
          simp [h0]
      _ = (M.qdim y : ℂ) * ∑ k ∈ J, M.sMatrix k y *
            ∑ i ∈ J, (M.fusion (M.dual a) k i : ℂ) * (M.qdim i : ℂ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hfusion_dual a i k]; ring
      _ = (M.qdim y : ℂ) * ∑ k ∈ J, M.sMatrix k y * ((M.qdim a : ℂ) * (M.qdim k : ℂ)) := by
          refine congrArg ((M.qdim y : ℂ) * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
          have hfull : ∑ i ∈ J, (M.fusion (M.dual a) k i : ℝ) * M.qdim i =
              ∑ i : Fin (n + 1), (M.fusion (M.dual a) k i : ℝ) * M.qdim i :=
            Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by
              have h0 : M.fusion (M.dual a) k i = 0 :=
                by_contra fun hnz ↦ hi (hJ_mul (hJ_dual ha) hk hnz)
              simp [h0]
          have hmulR : ∑ i ∈ J, (M.fusion (M.dual a) k i : ℝ) * M.qdim i =
              M.qdim a * M.qdim k := by rw [hfull, ← M.qdim_mul (M.dual a) k, M.qdim_dual]
          have hmulC : ∑ i ∈ J, (M.fusion (M.dual a) k i : ℂ) * (M.qdim i : ℂ) =
              (M.qdim a : ℂ) * (M.qdim k : ℂ) := by exact_mod_cast hmulR
          rw [hmulC]
      _ = (M.qdim a : ℂ) * (M.qdim y : ℂ) * F y := by
          simp_rw [F, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hF_mem (y : Fin (n + 1)) (hy : F y ≠ 0) : y ∈ K := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hs (a : Fin (n + 1)) (ha : a ∈ J) :
        M.sMatrix a y = (M.qdim a : ℂ) * (M.qdim y : ℂ) := mul_right_cancel₀ hy (hF_eig ha y)
    have hbr_simple {a : Fin (n + 1)} (ha : a ∈ J) :
        (β_ (e a).repr (e y).repr).hom ≫ (β_ (e y).repr (e a).repr).hom =
          𝟙 ((e a).repr ⊗ (e y).repr) := by
      have hbal := M.balancing a y; rw [hs a ha] at hbal
      let s := Finset.univ.filter fun k : Fin (n + 1) ↦ M.fusion a y k ≠ 0
      let wFn (k : Fin (n + 1)) : ℝ := (M.fusion a y k : ℝ) * M.qdim k
      have hw_sum : ∑ k ∈ s, (wFn k : ℂ) = (M.qdim a : ℂ) * (M.qdim y : ℂ) := by
        have hreal : ∑ k ∈ s, wFn k = M.qdim a * M.qdim y := by
          rw [M.qdim_mul a y]; simp only [wFn]
          exact Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by
            have h0 : M.fusion a y k = 0 :=
              by_contra fun hnz ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩)
            simp [h0]
        exact_mod_cast hreal
      have hsum_eq : ∑ k ∈ s, (wFn k : ℂ) * M.twist k =
          (M.twist a * M.twist y) * ∑ k ∈ s, (wFn k : ℂ) := by
        rw [hw_sum]
        have hmul := congrArg ((M.twist a * M.twist y) * ·) hbal.symm
        have hcancel : M.twist a * M.twist y * ((M.twist a)⁻¹ * (M.twist y)⁻¹) = 1 := by
          field_simp [M.twist_ne_zero a, M.twist_ne_zero y]
        rw [← mul_assoc, hcancel, one_mul] at hmul; rw [← hmul]
        refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ ?_).trans
          (Finset.sum_congr rfl fun k _ ↦ ?_)
        · have h0 : M.fusion a y k = 0 :=
            by_contra fun hnz ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩)
          simp [wFn, h0]
        · simp only [wFn, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      have hθ_eq (k : Fin (n + 1)) (hk : M.fusion a y k ≠ 0) :
          M.twist k = M.twist a * M.twist y :=
        Complex.eq_of_sum_mul_eq_of_norm_eq_one
          (by rw [norm_mul, M.norm_twist a, M.norm_twist y, mul_one])
          (fun l hl ↦ mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hl).2))
            (M.qdim_pos l))
          (fun l _ ↦ M.norm_twist l) hsum_eq k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      obtain ⟨ι, hι, f, hf, _, ⟨d⟩⟩ :=
        IsFiniteSemisimpleCategory.exists_biproduct_simples ((e a).repr ⊗ (e y).repr)
      let _ := hι; let _ := hf
      have htw_ay : B_pos.twist.hom.app ((e a).repr ⊗ (e y).repr) =
          (M.twist a * M.twist y) • 𝟙 ((e a).repr ⊗ (e y).repr) := by
        refine (cancel_mono d.hom).mp ?_
        rw [Linear.smul_comp]
        trans (M.twist a * M.twist y) • d.hom
        swap
        · exact congrArg ((M.twist a * M.twist y) • ·) (Category.id_comp d.hom).symm
        refine biproduct.hom_ext _ _ fun r ↦ ?_
        have hnat := B_pos.twist.hom.naturality (d.hom ≫ biproduct.π f r)
        dsimp only [Functor.id_map, Functor.id_obj] at hnat
        rw [Category.assoc, ← hnat]
        let k := e.symm (SimpleClasses.classOf (f r))
        have hfr : (e k).repr ≅ f r := by simpa [k] using SimpleClasses.classOfReprIso (f r)
        have htw_r : B_pos.twist.hom.app (f r) = M.twist k • 𝟙 (f r) := by
          have hnatr := B_pos.twist.hom.naturality hfr.hom
          dsimp only [Functor.id_map, Functor.id_obj] at hnatr
          rw [hR.map_twist k, Linear.smul_comp, Category.id_comp] at hnatr
          simpa [Linear.comp_smul, Category.assoc] using congrArg (hfr.inv ≫ ·) hnatr
        have hk_nz : M.fusion a y k ≠ 0 := by
          rw [← hR.map_fusion a y k, Equiv.apply_symm_apply,
            simpleMultiplicities_apply_eq_card f d (SimpleClasses.classOf (f r)),
            Nat.card_eq_fintype_card, Fintype.card_subtype]
          exact Finset.card_ne_zero.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
        rw [htw_r, hθ_eq k hk_nz, Linear.comp_smul, Linear.smul_comp, Category.comp_id]
      have htw_prod := B_pos.twist_tensor (e a).repr (e y).repr
      simp only [htw_ay, hR.map_twist a, hR.map_twist y, tensorHom_def,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, smul_smul, id_whiskerRight, whiskerLeft_id, Category.comp_id,
        Category.id_comp, Functor.id_obj, mul_comm (M.twist y)] at htw_prod
      exact (smul_right_injective _ (mul_ne_zero (M.twist_ne_zero a)
        (M.twist_ne_zero y)) htw_prod).symm
    let Q : ObjectProperty C := mugerCentralizerProp (fun Z ↦ Z = (e y).repr)
    suffices hQ : P ≤ Q from
      (mugerCentralizerProp_iff P (e y).repr).mpr fun X hX ↦
        (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mp
          ((BraidedCategory.braidedCentralizes_comm (e y).repr X).mp
            ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mpr
              ((mugerCentralizerProp_iff _ _).mp (hQ X hX) (e y).repr rfl)))
    rw [IsFusionSubcategory.eq_simpleSetObjProp P, IsFusionSubcategory.eq_simpleSetObjProp Q]
    intro X hX S hS
    let a := e.symm S
    have haJ : a ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [a] using hX S hS⟩
    refine (mugerCentralizerProp_iff _ _).mpr fun Z hZ ↦ ?_; subst hZ
    have hiso : S.repr ≅ (e a).repr :=
      eqToIso (congrArg SimpleClasses.repr (e.apply_symm_apply S)).symm
    calc (β_ (e y).repr S.repr).hom ≫ (β_ S.repr (e y).repr).hom
        = ((e y).repr ◁ hiso.hom) ≫ ((β_ (e y).repr (e a).repr).hom ≫
            (β_ (e a).repr (e y).repr).hom) ≫ ((e y).repr ◁ hiso.inv) := by
          rw [Category.assoc, braiding_naturality_right_assoc, braiding_naturality_left_assoc,
            ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
      _ = 𝟙 ((e y).repr ⊗ S.repr) := by
          have hbr_comm : (β_ (e y).repr (e a).repr).hom ≫ (β_ (e a).repr (e y).repr).hom =
              𝟙 ((e y).repr ⊗ (e a).repr) :=
            (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mp
              ((BraidedCategory.braidedCentralizes_comm (e a).repr (e y).repr).mp
                ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mpr
                  (hbr_simple haJ)))
          rw [hbr_comm, Category.id_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  have hF_of_K {y : Fin (n + 1)} (hy : y ∈ K) :
      F y = (frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory : ℂ) * (M.qdim y : ℂ) := by
    have hP'y : P' (e y).repr := (Finset.mem_filter.mp hy).2
    have hms (a : Fin (n + 1)) (ha : a ∈ J) :
        M.sMatrix a y = (M.qdim a : ℂ) * (M.qdim y : ℂ) := by
      have hbr : (β_ (e a).repr (e y).repr).hom ≫ (β_ (e y).repr (e a).repr).hom =
          𝟙 ((e a).repr ⊗ (e y).repr) :=
        (mugerCentralizerProp_iff P (e y).repr).mp hP'y (e a).repr (Finset.mem_filter.mp ha).2
      have hqa : quantumDim (e a).repr = (M.qdim a : ℂ) • 𝟙 (𝟙_ C) :=
        (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (quantumDim (e a).repr))).symm.trans
          (by rw [hR.map_qdim a])
      have hqy : quantumDim (e y).repr = (M.qdim y : ℂ) • 𝟙 (𝟙_ C) :=
        (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (quantumDim (e y).repr))).symm.trans
          (by rw [hR.map_qdim y])
      rw [← hR.map_sMatrix a y]
      refine (endAlgEquivOfSimple_apply_eq_iff (k := ℂ)
        (End.of (hopfLink (e a).repr (e y).repr)) _).mpr ?_
      rw [hopfLink_def, hbr, trace_id, quantumDim_tensor, hqa, hqy, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]
    calc F y = ∑ a ∈ J, (M.qdim a : ℂ) * ((M.qdim a : ℂ) * (M.qdim y : ℂ)) :=
          Finset.sum_congr rfl fun a ha ↦ by rw [hms a ha]
      _ = ((∑ a ∈ J, M.qdim a ^ 2 : ℝ) : ℂ) * (M.qdim y : ℂ) := by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Complex.ofReal_pow]; ring
      _ = (frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory : ℂ) * (M.qdim y : ℂ) := by rw [hFP_J]
  have hLHS : ∑ y : Fin (n + 1), F y * star (F y) =
      (((frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory) ^ 2 *
        frobeniusPerronGlobalDim.{w} ℂ P'.FullSubcategory : ℝ) : ℂ) := by
    calc ∑ y : Fin (n + 1), F y * star (F y)
        = ∑ y ∈ K, F y * star (F y) :=
          (Finset.sum_subset (Finset.subset_univ K) fun y _ hy ↦ by
            have h0 : F y = 0 := by_contra fun hne ↦ hy (hF_mem y hne)
            simp [h0]).symm
      _ = ∑ y ∈ K,
            ((frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory ^ 2 * M.qdim y ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun y hy ↦ by
            rw [hF_of_K hy, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
            push_cast; ring
      _ = (((frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory) ^ 2 *
            frobeniusPerronGlobalDim.{w} ℂ P'.FullSubcategory : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, ← Finset.mul_sum, hFP_K]
  have hRHS : ∑ y : Fin (n + 1), F y * star (F y) =
      (((frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory) *
        frobeniusPerronGlobalDim.{w} ℂ C : ℝ) : ℂ) := by
    calc ∑ y : Fin (n + 1), F y * star (F y)
        = ∑ a ∈ J, ∑ b ∈ J, ((M.qdim a : ℂ) * (M.qdim b : ℂ)) *
            ∑ y : Fin (n + 1), M.sMatrix a y * star (M.sMatrix b y) := by
          simp_rw [F, star_sum, star_mul', RCLike.star_def, Complex.conj_ofReal, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ a ∈ J, (M.qdim a : ℂ) ^ 2 * (M.globalDim : ℂ) :=
          Finset.sum_congr rfl fun a ha ↦ by
            rw [Finset.sum_eq_single a]
            · rw [M.sMatrix_orthog a a]; simp only [↓reduceIte, ← M.globalDim_def]; ring
            · intro b _ hb
              rw [M.sMatrix_orthog a b, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb]; simp
            · intro ha'; exact (ha' ha).elim
      _ = (((frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory) *
            frobeniusPerronGlobalDim.{w} ℂ C : ℝ) : ℂ) := by
          rw [← Finset.sum_mul, hG]
          simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, hFP_J]
          push_cast; convert rfl
  have hreal := Complex.ofReal_injective (hLHS.symm.trans hRHS)
  have hFP_pos : 0 < frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory :=
    lt_of_lt_of_le zero_lt_one (one_le_frobeniusPerronGlobalDim ℂ)
  exact mul_left_cancel₀ hFP_pos.ne' (by linear_combination hreal)

/-- **Unconditional Müger factorization equivalence**: if `C` is a complex pseudo-unitary modular
category and `P` is a modular fusion subcategory, then `deligneTensorFunctor (k := ℂ) P.ι P'.ι`
induces a braided pivotal `ℂ`-linear strong monoidal equivalence
`DeligneProd ℂ P.FullSubcategory (mugerCentralizerProp P).FullSubcategory ≌ C`. -/
@[expose] def mugerFactorizationEquiv (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory) :
    DeligneProd ℂ P.FullSubcategory (mugerCentralizerProp P).FullSubcategory ≌ C :=
  mugerFactorizationEquivOfFpDimMulEq P hModP
    (frobeniusPerronGlobalDim_mul_mugerCentralizer_eq P)

/-- The forward functor of `mugerFactorizationEquiv` is
`deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι`. -/
@[simp]
theorem mugerFactorizationEquiv_functor (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory) :
    (mugerFactorizationEquiv P hModP).functor =
      deligneTensorFunctor (k := ℂ) P.ι (mugerCentralizerProp P).ι := by rfl

/-- Additivity of `(mugerFactorizationEquiv P hModP).functor`. -/
instance instAdditive_mugerFactorizationEquiv (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory) :
    (mugerFactorizationEquiv P hModP).functor.Additive := by
  rw [mugerFactorizationEquiv_functor]; infer_instance

/-- `ℂ`-linearity of `(mugerFactorizationEquiv P hModP).functor`. -/
instance instLinear_mugerFactorizationEquiv (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory) :
    Functor.Linear ℂ (mugerFactorizationEquiv P hModP).functor := by
  rw [mugerFactorizationEquiv_functor]; infer_instance

/-- Braided strong monoidal structure on `(mugerFactorizationEquiv P hModP).functor`. -/
instance instBraidedMugerFactorizationEquiv (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory) :
    (mugerFactorizationEquiv P hModP).functor.Braided :=
  deligneTensorFunctorBraidedMugerCentralizer P

/-- Pivotal preservation for `(mugerFactorizationEquiv P hModP).functor`. -/
instance instIsPivotal_mugerFactorizationEquiv (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory) :
    let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
    (mugerFactorizationEquiv P hModP).functor.IsPivotal :=
  isPivotal_deligneTensorFunctor_muger P

/-- **Unconditional modularity of the Müger centralizer**: in a complex pseudo-unitary modular
category `C`, the Müger centralizer `(mugerCentralizerProp P).FullSubcategory` of any modular
fusion subcategory `P.FullSubcategory` is modular. -/
theorem isModularCategory_mugerCentralizer (P : ObjectProperty C) [IsFusionSubcategory P]
    [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory) :
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
    IsModularCategory ℂ (mugerCentralizerProp P).FullSubcategory :=
  isModularCategory_mugerCentralizer_of_fpDim_mul_eq P hModP
    (frobeniusPerronGlobalDim_mul_mugerCentralizer_eq P)

end GeneralDimensionFactorization

/-! ### 6. Specialization to Coprime Pointed Subgroups -/

section PointedCoprimeSpecialization

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)] (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C))
  [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]

/-- Global Frobenius–Perron dimension of the Müger centralizer of a coprime pointed subgroup `H`:
when `FPdim(C) = |H| * M`, `FPdim((C_pt(H))') = M`. -/
theorem frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroupProp_of_coprime {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ)) :
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
    frobeniusPerronGlobalDim.{w} ℂ
        (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)).FullSubcategory = (M : ℝ) := by
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
  dsimp only
  have hprod := card_mul_frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroup.{w} H
  dsimp only at hprod; rw [hFP, Nat.cast_mul] at hprod
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hprod

/-- **Coprime pointed Müger factorization equivalence**: if `FPdim(C) = |H| * M` with
`Nat.Coprime |H| M`, then `deligneTensorFunctor` gives a braided pivotal `ℂ`-linear strong
monoidal equivalence `DeligneProd ℂ C_pt(H) (C_pt(H))' ≌ C`. -/
@[expose] def pointedMugerFactorizationEquivOfCoprime {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    DeligneProd ℂ (pointedSubgroupProp.{w} ℂ H).FullSubcategory
      (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)).FullSubcategory ≌ C :=
  let P_H := pointedSubgroupProp.{w} ℂ H
  let _ := fullSubcategoryRigidCategory P_H
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P_H)
  have hModH :
      let _ := fullSubcategoryRigidCategory P_H; let _ := fullSubcategoryPivotalCategory P_H
      IsModularCategory ℂ P_H.FullSubcategory :=
    isModularCategory_pointedSubgroupProp_of_coprime H hFP hcop
  have hdim : frobeniusPerronGlobalDim.{w} ℂ P_H.FullSubcategory *
      frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P_H).FullSubcategory =
      frobeniusPerronGlobalDim.{w} ℂ C := by
    rw [frobeniusPerronGlobalDim_pointedSubgroupProp ℂ H,
      frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroupProp_of_coprime H hFP,
      hFP, Nat.cast_mul]
  mugerFactorizationEquivOfFpDimMulEq P_H hModH hdim

/-- The forward functor of `pointedMugerFactorizationEquivOfCoprime` is
`deligneTensorFunctor`. -/
@[simp]
theorem pointedMugerFactorizationEquivOfCoprime_functor {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    (pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor =
      deligneTensorFunctor (k := ℂ) (pointedSubgroupProp.{w} ℂ H).ι
        (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)).ι := by rfl

/-- Additivity of `(pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor`. -/
instance instAdditive_pointedMugerFactorizationEquivOfCoprime {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    (pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor.Additive := by
  rw [pointedMugerFactorizationEquivOfCoprime_functor]; infer_instance

/-- `ℂ`-linearity of `(pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor`. -/
instance instLinear_pointedMugerFactorizationEquivOfCoprime {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    Functor.Linear ℂ (pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor := by
  rw [pointedMugerFactorizationEquivOfCoprime_functor]; infer_instance

/-- Braided strong monoidal structure on
`(pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor`. -/
instance instBraidedPointedMugerFactorizationEquivOfCoprime {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    (pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor.Braided :=
  deligneTensorFunctorBraidedMugerCentralizer (pointedSubgroupProp.{w} ℂ H)

/-- Pivotal preservation for `(pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor`. -/
instance instIsPivotal_pointedMugerFactorizationEquivOfCoprime {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w} ℂ H)
    let _ := fullSubcategoryPivotalCategory (pointedSubgroupProp.{w} ℂ H)
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
    (pointedMugerFactorizationEquivOfCoprime H hFP hcop).functor.IsPivotal :=
  isPivotal_deligneTensorFunctor_muger (pointedSubgroupProp.{w} ℂ H)

/-- **Modularity of the Müger centralizer of a coprime pointed subgroup**: if `FPdim(C) = |H| * M`
with `Nat.Coprime |H| M`, then `(mugerCentralizerProp (pointedSubgroupProp ℂ H)).FullSubcategory`
is modular. -/
theorem isModularCategory_mugerCentralizer_pointedSubgroupProp_of_coprime {M : ℕ}
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ))
    (hcop : Nat.Coprime (Nat.card H) M) :
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H))
    IsModularCategory ℂ
      (mugerCentralizerProp (pointedSubgroupProp.{w} ℂ H)).FullSubcategory :=
  let P_H := pointedSubgroupProp.{w} ℂ H
  let _ := fullSubcategoryRigidCategory P_H
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P_H)
  have hModH :
      let _ := fullSubcategoryRigidCategory P_H; let _ := fullSubcategoryPivotalCategory P_H
      IsModularCategory ℂ P_H.FullSubcategory :=
    isModularCategory_pointedSubgroupProp_of_coprime H hFP hcop
  have hdim : frobeniusPerronGlobalDim.{w} ℂ P_H.FullSubcategory *
      frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P_H).FullSubcategory =
      frobeniusPerronGlobalDim.{w} ℂ C := by
    rw [frobeniusPerronGlobalDim_pointedSubgroupProp ℂ H,
      frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroupProp_of_coprime H hFP,
      hFP, Nat.cast_mul]
  isModularCategory_mugerCentralizer_of_fpDim_mul_eq P_H hModH hdim

end PointedCoprimeSpecialization

end CategoryTheory
