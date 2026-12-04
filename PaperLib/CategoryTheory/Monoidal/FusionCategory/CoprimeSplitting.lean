/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CenterDivisibility
public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

import PaperLib.CategoryTheory.Monoidal.FusionCategory.TransparentBosons
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Semisimple.Monoidal

/-!
# Graded Fusion Subcategories and Coprime Deligne Splitting

Develops graded fusion subcategories associated with subgroups of the universal grading group and
the coprime Deligne tensor product factorization of complex braided fusion categories equipped
with their canonical positive spherical pivotal structure.

## Main declarations

* `PaperLib.CategoryTheory.gradedSubgroupProp`,
  `PaperLib.CategoryTheory.instIsFusionSubcategoryGradedSubgroupProp`,
  `PaperLib.CategoryTheory.frobeniusPerronGlobalDim_gradedSubgroupProp`.
* `PaperLib.CategoryTheory.coprime_centralizes`,
  `PaperLib.CategoryTheory.coprimeDeligneEquiv`.

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
* [M. Müger, *On the structure of modular categories*, Proc. London Math. Soc. (3) 87 (2003),
  291–308][Mug03] (DOI `10.1112/S0024611503014187`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.ExactPairing TauCeti

universe w' v u

namespace PaperLib.CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### 1. Graded Fusion Subcategories -/

section GradedSubcategories

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]

/-- The full subcategory of `C` spanned by simple objects whose universal grading degree lies in
a subgroup `H ≤ universalGradingGroup C`. -/
def gradedSubgroupProp (H : Subgroup (universalGradingGroup C)) : ObjectProperty C :=
  simpleSetObjProp { S : SimpleClasses C | universalGradingGroup.degree S ∈ H }

/-- Every subgroup `H ≤ universalGradingGroup C` defines a fusion subcategory
`gradedSubgroupProp H`. -/
instance instIsFusionSubcategoryGradedSubgroupProp (H : Subgroup (universalGradingGroup C)) :
    IsFusionSubcategory (gradedSubgroupProp H) := by
  rw [gradedSubgroupProp, isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, ?_, ?_⟩
  · change universalGradingGroup.degree (SimpleClasses.classOf (𝟙_ C)) ∈ H
    rw [universalGradingGroup.degree_unit]
    exact H.one_mem
  · intro S hS T hT U hU
    obtain ⟨f, hf⟩ := (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff
      (S.repr ⊗ T.repr) U.repr).mp (by rwa [SimpleClasses.classOf_repr])
    change universalGradingGroup.degree U ∈ H
    rw [universalGradingGroup.degree_mul S T U f hf]
    exact H.mul_mem hS hT
  · intro S hS
    change universalGradingGroup.degree S.dual ∈ H
    rw [universalGradingGroup.degree_dual]
    exact H.inv_mem hS

/-- The Frobenius–Perron dimension of `gradedSubgroupProp H` equals `|H| * FPdim(C_ad)`. -/
theorem frobeniusPerronGlobalDim_gradedSubgroupProp (H : Subgroup (universalGradingGroup C)) :
    let _ := fullSubcategoryRigidCategory (gradedSubgroupProp H)
    let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (gradedSubgroupProp H).FullSubcategory =
      (Nat.card H : ℝ) *
        TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (adjointSubcatProp C).FullSubcategory := by
  classical
  let _ := fullSubcategoryRigidCategory (gradedSubgroupProp H)
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp C)
  let _ : Fintype (universalGradingGroup C) := Fintype.ofFinite _
  dsimp only
  rw [frobeniusPerronGlobalDim_fullSubcategory (gradedSubgroupProp H) ℂ]
  have hfilt :
      Finset.univ.filter (fun S : SimpleClasses C ↦ gradedSubgroupProp H S.repr) =
        Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S ∈ H) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gradedSubgroupProp,
      simpleSetObjProp_repr_iff, Set.mem_ofPred_eq]
  rw [hfilt]
  have hfib :
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S ∈ H),
        TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 =
      ∑ g ∈ Finset.univ.filter (fun g : universalGradingGroup C ↦ g ∈ H),
        ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = g),
          TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := universalGradingGroup.degree)
      (t := Finset.univ.filter (fun g : universalGradingGroup C ↦ g ∈ H))
      (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩)]
    refine Finset.sum_congr rfl fun g hg ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨by rw [h2]; exact (Finset.mem_filter.mp hg).2, h2⟩⟩
  rw [hfib]
  have hconst : ∀ g ∈ Finset.univ.filter (fun g : universalGradingGroup C ↦ g ∈ H),
      ∑ S ∈ Finset.univ.filter (fun S : SimpleClasses C ↦ universalGradingGroup.degree S = g),
        TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (adjointSubcatProp C).FullSubcategory :=
    fun g _ ↦ sum_sq_frobeniusPerronDim_of_degree_eq ℂ g
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

end GradedSubcategories

/-! ### 3. Coprime Centralization and Deligne Splitting -/

section CoprimeDeligneSplitting

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [PivotalCategory C]
  [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)] in
private lemma finrank_hom_of_trivial_inter
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    (hinter : ∀ (Z : C) [Simple Z], A Z → B Z → Nonempty (Z ≅ 𝟙_ C))
    {X Y : C} (hX : A X) (hY : B Y) :
    Module.finrank ℂ (X ⟶ Y) =
      Module.finrank ℂ (X ⟶ 𝟙_ C) * Module.finrank ℂ (𝟙_ C ⟶ Y) := by
  classical
  obtain ⟨ι, hι, f, hf, _, ⟨eX⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  obtain ⟨κ, hκ, g, hg, _, ⟨eY⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
  let _ := hι; let _ := hκ; let _ := hf; let _ := hg
  have hterm (i : ι) (j : κ) :
      Module.finrank ℂ (f i ⟶ g j) =
        Module.finrank ℂ (f i ⟶ 𝟙_ C) * Module.finrank ℂ (𝟙_ C ⟶ g j) := by
    have hAf : A (f i) :=
      have _ : Mono (biproduct.ι f i ≫ eX.inv) :=
        mono_of_ne_zero_from_simple (biproduct_ι_comp_inv_ne_zero eX i)
      A.prop_of_mono (biproduct.ι f i ≫ eX.inv) hX
    have hBg : B (g j) :=
      have _ : Mono (biproduct.ι g j ≫ eY.inv) :=
        mono_of_ne_zero_from_simple (biproduct_ι_comp_inv_ne_zero eY j)
      B.prop_of_mono (biproduct.ι g j ≫ eY.inv) hY
    have hiff : Nonempty (f i ≅ g j) ↔ Nonempty (f i ≅ 𝟙_ C) ∧ Nonempty (𝟙_ C ≅ g j) := by
      refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨⟨e1⟩, ⟨e2⟩⟩ ↦ ⟨e1 ≪≫ e2⟩⟩
      have hBf : B (f i) := B.prop_of_iso φ.symm hBg
      obtain ⟨e1⟩ := hinter (f i) hAf hBf
      exact ⟨⟨e1⟩, ⟨e1.symm ≪≫ φ⟩⟩
    rw [finrank_hom_simple_simple, finrank_hom_simple_simple, finrank_hom_simple_simple]
    by_cases h1 : Nonempty (f i ≅ 𝟙_ C) <;> by_cases h2 : Nonempty (𝟙_ C ≅ g j) <;>
      simp [hiff, h1, h2]
  rw [(Linear.homCongr ℂ eX eY).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr ℂ eX (Iso.refl (𝟙_ C))).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) eY).finrank_eq, TauCeti.finrank_homTo_biproduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [TauCeti.finrank_homTo_biproduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j

omit [BraidedCategory C] [PivotalCategory C] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
private lemma finrank_hom_tensor_of_trivial_inter
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    (hinter : ∀ (Z : C) [Simple Z], A Z → B Z → Nonempty (Z ≅ 𝟙_ C))
    (X₁ X₂ : A.FullSubcategory) [Simple X₁] [Simple X₂]
    (Y₁ Y₂ : B.FullSubcategory) [Simple Y₁] [Simple Y₂]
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
  have hPA : A (X₂.objᘁ ⊗ X₁.obj) :=
    A.prop_tensor (IsFusionSubcategory.rightDual X₂.property) X₁.property
  have hPB : B (Y₂.obj ⊗ Y₁.objᘁ) :=
    B.prop_tensor Y₂.property (IsFusionSubcategory.rightDual Y₁.property)
  rw [eTot.finrank_eq, finrank_hom_of_trivial_inter A B hinter hPA hPB]
  let eL := (TauCeti.tensorLeftHomLinearEquiv ℂ X₁.obj X₂.obj X₂.objᘁ (𝟙_ C)).trans
    (Linear.homCongr ℂ (Iso.refl X₁.obj) (ρ_ X₂.obj))
  let eR := ((TauCeti.tensorRightHomLinearEquiv ℂ (𝟙_ C) Y₁.obj Y₁.objᘁ Y₂.obj).symm).trans
    (Linear.homCongr ℂ (λ_ Y₁.obj) (Iso.refl Y₂.obj))
  rw [eL.finrank_eq, eR.finrank_eq, finrank_hom_simple_simple, finrank_hom_simple_simple]
  have hX : Nonempty (X₁.obj ≅ X₂.obj) ↔ Nonempty (X₁ ≅ X₂) :=
    ⟨fun ⟨i⟩ ↦ ⟨A.isoMk i⟩, fun ⟨i⟩ ↦ ⟨A.ι.mapIso i⟩⟩
  have hY : Nonempty (Y₁.obj ≅ Y₂.obj) ↔ Nonempty (Y₁ ≅ Y₂) :=
    ⟨fun ⟨i⟩ ↦ ⟨B.isoMk i⟩, fun ⟨i⟩ ↦ ⟨B.ι.mapIso i⟩⟩
  by_cases h1 : Nonempty (X₁ ≅ X₂) <;> by_cases h2 : Nonempty (Y₁ ≅ Y₂) <;> simp [hX, hY, h1, h2]

omit [BraidedCategory C] [PivotalCategory C] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
private lemma simple_tensor_of_trivial_inter
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    (hinter : ∀ (Z : C) [Simple Z], A Z → B Z → Nonempty (Z ≅ 𝟙_ C))
    (X : A.FullSubcategory) [Simple X] (Y : B.FullSubcategory) [Simple Y] :
    Simple (X.obj ⊗ Y.obj) := by
  classical
  apply simple_of_finrank_end_eq_one
  rw [finrank_hom_tensor_of_trivial_inter A B hinter X X Y Y]
  simp [Nonempty.intro (Iso.refl _)]

private lemma natCard_universalGradingGroup_dvd_fpDim
    {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ D)] [EssentiallySmall.{w'} D] [Fintype (SimpleClasses D)]
    {d : ℕ} (hd : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ D = (d : ℝ)) :
    Nat.card (universalGradingGroup D) ∣ d := by
  let _ := fullSubcategoryRigidCategory (adjointSubcatProp D)
  have hfac := frobeniusPerronGlobalDim_eq_card_universalGradingGroup_mul_adjoint (C := D) ℂ
  dsimp only at hfac
  obtain ⟨m, hm⟩ := isWeaklyIntegral_fullSubcategory ⟨d, hd⟩ (adjointSubcatProp D)
  rw [hd, hm] at hfac
  exact ⟨m, by exact_mod_cast hfac⟩

/-- **Mutual centralization of coprime fusion subcategories**: if `A, B ⊆ C` are fusion
subcategories with coprime integer Frobenius–Perron dimensions, then every `X ∈ A` and `Y ∈ B`
double-braid trivially. -/
theorem coprime_centralizes
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂)
    (hd₁ : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ A.FullSubcategory = (d₁ : ℝ))
    (hd₂ : let _ := fullSubcategoryRigidCategory B
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ B.FullSubcategory = (d₂ : ℝ))
    {X Y : C} (hX : A X) (hY : B Y) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  classical
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryRigidCategory B
  have hinter : ∀ (Z : C) [Simple Z], A Z → B Z → Nonempty (Z ≅ 𝟙_ C) :=
    fun Z _ hZA hZB ↦ coprime_inter_nonempty_iso_unit hpos A B hcop hd₁ hd₂ hZA hZB
  have hex (S : SimpleClasses A.FullSubcategory) (T : SimpleClasses B.FullSubcategory) :
      ∃ c : ℂˣ, (β_ S.repr.obj T.repr.obj).hom ≫ (β_ T.repr.obj S.repr.obj).hom =
        (c : ℂ) • 𝟙 (S.repr.obj ⊗ T.repr.obj) := by
    have _ : Simple (S.repr.obj ⊗ T.repr.obj) :=
      simple_tensor_of_trivial_inter A B hinter S.repr T.repr
    exact doubleBraiding_eq_smul_of_simple_tensor
  choose lam hlam using hex
  have hmul_left (T : SimpleClasses B.FullSubcategory) :
      ∀ (S₁ S₂ U : SimpleClasses A.FullSubcategory) (f : U.repr ⟶ S₁.repr ⊗ S₂.repr),
        f ≠ 0 → lam U T = lam S₁ T * lam S₂ T := by
    intro S₁ S₂ U f hf
    let f' : U.repr.obj ⟶ S₁.repr.obj ⊗ S₂.repr.obj := A.ι.map f
    have hdb : (β_ (S₁.repr.obj ⊗ S₂.repr.obj) T.repr.obj).hom ≫
        (β_ T.repr.obj (S₁.repr.obj ⊗ S₂.repr.obj)).hom =
        ((lam S₁ T * lam S₂ T : ℂˣ) : ℂ) • 𝟙 ((S₁.repr.obj ⊗ S₂.repr.obj) ⊗ T.repr.obj) := by
      simpa using doubleBraiding_tensor_left_smul (hlam S₁ T) (hlam S₂ T)
    have hnat : (f' ▷ T.repr.obj) ≫ (β_ (S₁.repr.obj ⊗ S₂.repr.obj) T.repr.obj).hom ≫
        (β_ T.repr.obj (S₁.repr.obj ⊗ S₂.repr.obj)).hom =
        ((β_ U.repr.obj T.repr.obj).hom ≫ (β_ T.repr.obj U.repr.obj).hom) ≫ (f' ▷ T.repr.obj) := by
      rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
    rw [hdb, hlam U T, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      at hnat
    have hfT_ne : f' ▷ T.repr.obj ≠ 0 := by
      intro h0
      have _ : Simple U.repr.obj := (simple_iff_simple_obj U.repr).1 inferInstance
      have _ : Simple T.repr.obj := (simple_iff_simple_obj T.repr).1 inferInstance
      let _ : SphericalCategory C :=
        TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun Z _ ↦ hpos Z)
      have h1 : f' ▷ (T.repr.obj ⊗ T.repr.objᘁ) = 0 := by
        calc f' ▷ (T.repr.obj ⊗ T.repr.objᘁ)
            = (α_ U.repr.obj T.repr.obj T.repr.objᘁ).inv ≫ (f' ▷ T.repr.obj) ▷ T.repr.objᘁ ≫
                (α_ (S₁.repr.obj ⊗ S₂.repr.obj) T.repr.obj T.repr.objᘁ).hom := by monoidal
          _ = 0 := by rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
      have h2 : f' ▷ 𝟙_ C = 0 := by
        have hcomp := congrArg (fun k ↦ (U.repr.obj ◁ η_ T.repr.obj T.repr.objᘁ) ≫ k ≫
          ((S₁.repr.obj ⊗ S₂.repr.obj) ◁
            (@ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj
              (pivotalExactPairing T.repr.obj)))) h1
        simp only [zero_comp, comp_zero] at hcomp
        have hdimT : η_ T.repr.obj T.repr.objᘁ ≫
            @ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj (pivotalExactPairing T.repr.obj) =
            (TauCeti.frobeniusPerronDim.{w'} ℂ T.repr.obj : ℂ) • 𝟙 (𝟙_ C) := by
          have hl := hpos T.repr.obj
          rw [TauCeti.leftDim_eq_rightDim, TauCeti.rightDim_eq_rightTrace, TauCeti.rightTrace_def,
            Iso.hom_inv_id, id_whiskerRight, Category.id_comp] at hl
          exact hl
        have h3 : (U.repr.obj ◁ η_ T.repr.obj T.repr.objᘁ) ≫ f' ▷ (T.repr.obj ⊗ T.repr.objᘁ) ≫
            ((S₁.repr.obj ⊗ S₂.repr.obj) ◁
              (@ExactPairing.evaluation C _ _ T.repr.objᘁ T.repr.obj
                (pivotalExactPairing T.repr.obj))) =
            (TauCeti.frobeniusPerronDim.{w'} ℂ T.repr.obj : ℂ) • (f' ▷ 𝟙_ C) := by
          rw [whisker_exchange_assoc, ← whiskerLeft_comp, hdimT,
            MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, whiskerLeft_id, Category.comp_id]
        rw [h3] at hcomp
        exact (smul_eq_zero.mp hcomp).resolve_left <|
          Complex.ofReal_ne_zero.mpr (TauCeti.frobeniusPerronDim_pos_of_simple ℂ T.repr.obj).ne'
      have h3 : f' = 0 := by
        calc f' = (ρ_ U.repr.obj).inv ≫ (f' ▷ 𝟙_ C) ≫ (ρ_ (S₁.repr.obj ⊗ S₂.repr.obj)).hom := by
              monoidal
          _ = 0 := by rw [h2, zero_comp, comp_zero]
      exact hf (A.ι.map_injective (by simpa [f'] using h3))
    exact Units.ext (smul_left_injective ℂ hfT_ne hnat.symm)
  have hmul_right (S : SimpleClasses A.FullSubcategory) :
      ∀ (T₁ T₂ U : SimpleClasses B.FullSubcategory) (f : U.repr ⟶ T₁.repr ⊗ T₂.repr),
        f ≠ 0 → lam S U = lam S T₁ * lam S T₂ := by
    intro T₁ T₂ U f hf
    let f' : U.repr.obj ⟶ T₁.repr.obj ⊗ T₂.repr.obj := B.ι.map f
    have hdb : (β_ S.repr.obj (T₁.repr.obj ⊗ T₂.repr.obj)).hom ≫
        (β_ (T₁.repr.obj ⊗ T₂.repr.obj) S.repr.obj).hom =
        ((lam S T₁ * lam S T₂ : ℂˣ) : ℂ) • 𝟙 (S.repr.obj ⊗ (T₁.repr.obj ⊗ T₂.repr.obj)) := by
      simpa using doubleBraiding_tensor_right_smul (hlam S T₁) (hlam S T₂)
    have hnat : (S.repr.obj ◁ f') ≫ (β_ S.repr.obj (T₁.repr.obj ⊗ T₂.repr.obj)).hom ≫
        (β_ (T₁.repr.obj ⊗ T₂.repr.obj) S.repr.obj).hom =
        ((β_ S.repr.obj U.repr.obj).hom ≫ (β_ U.repr.obj S.repr.obj).hom) ≫ (S.repr.obj ◁ f') := by
      rw [braiding_naturality_right_assoc, braiding_naturality_left, Category.assoc]
    rw [hdb, hlam S U, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      at hnat
    have hSf_ne : S.repr.obj ◁ f' ≠ 0 := by
      intro h0
      have _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).1 inferInstance
      have h1 : (S.repr.objᘁ ⊗ S.repr.obj) ◁ f' = 0 := by
        calc (S.repr.objᘁ ⊗ S.repr.obj) ◁ f'
            = (α_ S.repr.objᘁ S.repr.obj U.repr.obj).hom ≫ (S.repr.objᘁ ◁ (S.repr.obj ◁ f')) ≫
                (α_ S.repr.objᘁ S.repr.obj (T₁.repr.obj ⊗ T₂.repr.obj)).inv := by monoidal
          _ = 0 := by rw [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
      have h2 : 𝟙_ C ◁ f' = 0 := by
        have hcomp := congrArg (fun k ↦
          ((@ExactPairing.coevaluation C _ _ S.repr.objᘁ S.repr.obj
              (pivotalExactPairing S.repr.obj)) ▷ U.repr.obj) ≫ k ≫
          (ε_ S.repr.obj S.repr.objᘁ ▷ (T₁.repr.obj ⊗ T₂.repr.obj))) h1
        simp only [zero_comp, comp_zero] at hcomp
        have hdimS : (@ExactPairing.coevaluation C _ _ S.repr.objᘁ S.repr.obj
              (pivotalExactPairing S.repr.obj)) ≫ ε_ S.repr.obj S.repr.objᘁ =
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr.obj : ℂ) • 𝟙 (𝟙_ C) := by
          have hl := hpos S.repr.obj
          rw [TauCeti.leftDim_eq_leftTrace, TauCeti.leftTrace_def, Iso.hom_inv_id,
            whiskerLeft_id, Category.id_comp] at hl
          exact hl
        have h3 : ((@ExactPairing.coevaluation C _ _ S.repr.objᘁ S.repr.obj
              (pivotalExactPairing S.repr.obj)) ▷ U.repr.obj) ≫
            (S.repr.objᘁ ⊗ S.repr.obj) ◁ f' ≫
            (ε_ S.repr.obj S.repr.objᘁ ▷ (T₁.repr.obj ⊗ T₂.repr.obj)) =
            (TauCeti.frobeniusPerronDim.{w'} ℂ S.repr.obj : ℂ) • (𝟙_ C ◁ f') := by
          rw [← whisker_exchange_assoc, ← comp_whiskerRight, hdimS,
            MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul, Category.comp_id]
        rw [h3] at hcomp
        exact (smul_eq_zero.mp hcomp).resolve_left <|
          Complex.ofReal_ne_zero.mpr (TauCeti.frobeniusPerronDim_pos_of_simple ℂ S.repr.obj).ne'
      have h3 : f' = 0 := by
        calc f' = (λ_ U.repr.obj).inv ≫ (𝟙_ C ◁ f') ≫ (λ_ (T₁.repr.obj ⊗ T₂.repr.obj)).hom := by
              monoidal
          _ = 0 := by rw [h2, zero_comp, comp_zero]
      exact hf (B.ι.map_injective (by simpa [f'] using h3))
    exact Units.ext (smul_left_injective ℂ hSf_ne hnat.symm)
  have hlam_one (S : SimpleClasses A.FullSubcategory) (T : SimpleClasses B.FullSubcategory) :
      lam S T = 1 := by
    let φL : universalGradingGroup A.FullSubcategory →* ℂˣ :=
      universalGradingGroup.lift (fun S' ↦ lam S' T) (hmul_left T)
    let φR : universalGradingGroup B.FullSubcategory →* ℂˣ :=
      universalGradingGroup.lift (fun T' ↦ lam S T') (hmul_right S)
    have hpowL : (lam S T) ^ Nat.card (universalGradingGroup A.FullSubcategory) = 1 := by
      have hφ : φL (universalGradingGroup.degree S) = lam S T :=
        universalGradingGroup.lift_degree _ _ S
      let _ : Fintype (universalGradingGroup A.FullSubcategory) := Fintype.ofFinite _
      rw [← hφ, ← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
    have hpowR : (lam S T) ^ Nat.card (universalGradingGroup B.FullSubcategory) = 1 := by
      have hφ : φR (universalGradingGroup.degree T) = lam S T :=
        universalGradingGroup.lift_degree _ _ T
      let _ : Fintype (universalGradingGroup B.FullSubcategory) := Fintype.ofFinite _
      rw [← hφ, ← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
    exact unit_eq_one_of_pow_eq_one_coprime hpowL hpowR
      ((hcop.coprime_dvd_left (natCard_universalGradingGroup_dvd_fpDim hd₁)).coprime_dvd_right
        (natCard_universalGradingGroup_dvd_fpDim hd₂))
  have hsimple_X (S : SimpleClasses A.FullSubcategory) :
      (β_ S.repr.obj Y).hom ≫ (β_ Y S.repr.obj).hom = 𝟙 (S.repr.obj ⊗ Y) := by
    obtain ⟨κ, hκ, g, hg, _, ⟨eY⟩⟩ :=
      IsFiniteSemisimpleCategory.exists_biproduct_simples (⟨Y, hY⟩ : B.FullSubcategory)
    let _ := hκ; let _ := hg
    have hg_id (j : κ) :
        (β_ S.repr.obj (g j).obj).hom ≫ (β_ (g j).obj S.repr.obj).hom =
          𝟙 (S.repr.obj ⊗ (g j).obj) := by
      have h0 := hlam S (SimpleClasses.classOf (g j))
      rw [hlam_one, Units.val_one] at h0
      have h := doubleBraiding_eq_smul_of_iso_right (X := S.repr.obj)
        (B.ι.mapIso (SimpleClasses.classOfReprIso (g j))) h0
      rwa [one_smul] at h
    let eY' : Y ≅ ⨁ fun j : κ ↦ (g j).obj := B.ι.mapIso eY ≪≫ B.ι.mapBiproduct g
    have hbip : (β_ S.repr.obj (⨁ fun j : κ ↦ (g j).obj)).hom ≫
        (β_ (⨁ fun j : κ ↦ (g j).obj) S.repr.obj).hom =
        𝟙 (S.repr.obj ⊗ ⨁ fun j : κ ↦ (g j).obj) := by
      let eB := (MonoidalCategory.tensorLeft S.repr.obj).mapBiproduct (fun j : κ ↦ (g j).obj)
      rw [← cancel_epi eB.inv]
      apply biproduct.hom_ext'
      intro j
      have hι : biproduct.ι ((MonoidalCategory.tensorLeft S.repr.obj).obj ∘
          fun k ↦ (g k).obj) j ≫ eB.inv = S.repr.obj ◁ biproduct.ι (fun k ↦ (g k).obj) j := by
        rw [Functor.mapBiproduct_inv, biproduct.ι_desc]; rfl
      have h1 : eB.inv ≫ 𝟙 (S.repr.obj ⊗ ⨁ fun k : κ ↦ (g k).obj) = eB.inv := Category.comp_id _
      rw [h1, ← Category.assoc, hι, braiding_naturality_right_assoc,
        braiding_naturality_left, reassoc_of% (hg_id j)]
    have h := doubleBraiding_eq_smul_of_iso_right eY'.symm (by rw [one_smul]; exact hbip)
    rwa [one_smul] at h
  obtain ⟨ι, hι, f, hf, _, ⟨eX⟩⟩ :=
    IsFiniteSemisimpleCategory.exists_biproduct_simples (⟨X, hX⟩ : A.FullSubcategory)
  let _ := hι; let _ := hf
  have hf_id (i : ι) : (β_ (f i).obj Y).hom ≫ (β_ Y (f i).obj).hom = 𝟙 ((f i).obj ⊗ Y) := by
    have h := doubleBraiding_eq_smul_of_iso_left (Y := Y)
      (A.ι.mapIso (SimpleClasses.classOfReprIso (f i)))
      (by rw [one_smul]; exact hsimple_X (SimpleClasses.classOf (f i)))
    rwa [one_smul] at h
  let eX' : X ≅ ⨁ fun i : ι ↦ (f i).obj := A.ι.mapIso eX ≪≫ A.ι.mapBiproduct f
  have hbip : (β_ (⨁ fun i : ι ↦ (f i).obj) Y).hom ≫
      (β_ Y (⨁ fun i : ι ↦ (f i).obj)).hom = 𝟙 ((⨁ fun i : ι ↦ (f i).obj) ⊗ Y) := by
    let eB := (MonoidalCategory.tensorRight Y).mapBiproduct (fun i : ι ↦ (f i).obj)
    rw [← cancel_epi eB.inv]
    apply biproduct.hom_ext'
    intro i
    have hι : biproduct.ι ((MonoidalCategory.tensorRight Y).obj ∘
        fun k ↦ (f k).obj) i ≫ eB.inv = biproduct.ι (fun k ↦ (f k).obj) i ▷ Y := by
      rw [Functor.mapBiproduct_inv, biproduct.ι_desc]; rfl
    have h1 : eB.inv ≫ 𝟙 ((⨁ fun k : ι ↦ (f k).obj) ⊗ Y) = eB.inv := Category.comp_id _
    rw [h1, ← Category.assoc, hι, braiding_naturality_left_assoc,
      braiding_naturality_right, reassoc_of% (hf_id i)]
  have h := doubleBraiding_eq_smul_of_iso_left eX'.symm (by rw [one_smul]; exact hbip)
  rwa [one_smul] at h

/-- **Coprime Deligne Splitting Theorem**: if `A, B ⊆ C` are fusion subcategories of a weakly
integral complex braided fusion category with canonical positive pivotal structure whose integer
Frobenius–Perron dimensions `d₁, d₂` are coprime and satisfy `d₁ * d₂ = FPdim(C)`, then
`deligneTensorFunctor A.ι B.ι` yields a braided `ℂ`-linear additive strong monoidal equivalence
`DeligneProd ℂ A.FullSubcategory B.FullSubcategory ≌ C`. -/
theorem coprimeDeligneEquiv
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A B : ObjectProperty C) [IsFusionSubcategory A] [IsFusionSubcategory B]
    {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂)
    (hd₁ : let _ := fullSubcategoryRigidCategory A
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ A.FullSubcategory = (d₁ : ℝ))
    (hd₂ : let _ := fullSubcategoryRigidCategory B
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ B.FullSubcategory = (d₂ : ℝ))
    (hprod : ((d₁ * d₂ : ℕ) : ℝ) = TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C) :
    let _ := fullSubcategoryRigidCategory A
    let _ := fullSubcategoryRigidCategory B
    ∃ (e : DeligneProd ℂ A.FullSubcategory B.FullSubcategory ≌ C),
      e.functor = deligneTensorFunctor (k := ℂ) A.ι B.ι ∧
      ∃ (_ : e.functor.Additive) (_ : Functor.Linear ℂ e.functor) (_ : e.functor.Braided),
        True := by
  classical
  let _ := fullSubcategoryRigidCategory A
  let _ := fullSubcategoryRigidCategory B
  let F := deligneTensorFunctor (k := ℂ) A.ι B.ι
  have hinter : ∀ (Z : C) [Simple Z], A Z → B Z → Nonempty (Z ≅ 𝟙_ C) :=
    fun Z _ hZA hZB ↦ coprime_inter_nonempty_iso_unit hpos A B hcop hd₁ hd₂ hZA hZB
  have hcent : ∀ (X : A.FullSubcategory) (Y : B.FullSubcategory),
      BraidedCategory.BraidedCentralizes (A.ι.obj X) (B.ι.obj Y) := fun X Y ↦
    (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding X.obj Y.obj).mpr
      (coprime_centralizes hpos A B hcop hd₁ hd₂ X.property Y.property)
  let _ : F.Braided := deligneTensorFunctorBraided (k := ℂ) A.ι B.ι hcent
  have hfin_box (S₁ S₂ : SimpleClasses A.FullSubcategory)
      (T₁ T₂ : SimpleClasses B.FullSubcategory) :
      Module.finrank ℂ (F.obj (deligneBox ℂ S₁.repr T₁.repr) ⟶
          F.obj (deligneBox ℂ S₂.repr T₂.repr)) =
        if S₁ = S₂ ∧ T₁ = T₂ then 1 else 0 := by
    let i₁ := deligneTensorFunctorObjBoxIso (k := ℂ) A.ι B.ι S₁.repr T₁.repr
    let i₂ := deligneTensorFunctorObjBoxIso (k := ℂ) A.ι B.ι S₂.repr T₂.repr
    rw [(Linear.homCongr ℂ i₁ i₂).finrank_eq]
    change Module.finrank ℂ (S₁.repr.obj ⊗ T₁.repr.obj ⟶ S₂.repr.obj ⊗ T₂.repr.obj) = _
    rw [finrank_hom_tensor_of_trivial_inter A B hinter S₁.repr S₂.repr T₁.repr T₂.repr,
      ← SimpleClasses.eq_iff_nonempty_iso, ← SimpleClasses.eq_iff_nonempty_iso]
    by_cases hS : S₁ = S₂ <;> by_cases hT : T₁ = T₂ <;> simp [hS, hT]
  have hinj_box (S₁ S₂ : SimpleClasses A.FullSubcategory)
      (T₁ T₂ : SimpleClasses B.FullSubcategory) :
      Function.Injective (F.map (X := deligneBox ℂ S₁.repr T₁.repr)
        (Y := deligneBox ℂ S₂.repr T₂.repr)) := by
    let U₁ := deligneBox ℂ S₁.repr T₁.repr; let U₂ := deligneBox ℂ S₂.repr T₂.repr
    change Function.Injective (F.mapLinearMap ℂ (X := U₁) (Y := U₂))
    by_cases h : S₁ = S₂ ∧ T₁ = T₂
    · rcases h with ⟨rfl, rfl⟩
      have hdom : Module.finrank ℂ (U₁ ⟶ U₁) = 1 := by rw [finrank_hom_simpleBox]; simp
      have hcod : Module.finrank ℂ (F.obj U₁ ⟶ F.obj U₁) = 1 := by rw [hfin_box]; simp
      rw [← LinearMap.ker_eq_bot]
      by_contra hbot
      have htop : LinearMap.ker (F.mapLinearMap ℂ (X := U₁) (Y := U₁)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
          rw [hdom]; exact Nat.pos_of_ne_zero fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
      have hid0 : F.map (𝟙 U₁) = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
      rw [F.map_id] at hid0
      have _ : Subsingleton (F.obj U₁ ⟶ F.obj U₁) :=
        ⟨fun f g ↦ by rw [← Category.id_comp f, ← Category.id_comp g, hid0, zero_comp, zero_comp]⟩
      have h0 : Module.finrank ℂ (F.obj U₁ ⟶ F.obj U₁) = 0 := Module.finrank_zero_of_subsingleton
      omega
    · have hdom0 : Module.finrank ℂ (U₁ ⟶ U₂) = 0 := by
        rw [finrank_hom_simpleBox, ite_eq_right h]
      have _ : Subsingleton (U₁ ⟶ U₂) := Module.finrank_zero_iff.mp hdom0
      exact Function.injective_of_subsingleton _
  have hfin_eq (M N : DeligneProd ℂ A.FullSubcategory B.FullSubcategory) :
      Module.finrank ℂ (F.obj M ⟶ F.obj N) = Module.finrank ℂ (M ⟶ N) := by
    obtain ⟨ι, hι, p, ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox ℂ M
    obtain ⟨κ, hκ, q, ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox ℂ N
    let _ := hι; let _ := hκ
    rw [(Linear.homCongr ℂ (F.mapIso eM ≪≫ F.mapBiproduct _)
          (F.mapIso eN ≪≫ F.mapBiproduct _)).finrank_eq,
      (Linear.homCongr ℂ eM eN).finrank_eq,
      TauCeti.finrank_hom_biproduct, TauCeti.finrank_hom_biproduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.finrank_homTo_biproduct, TauCeti.finrank_homTo_biproduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [Function.comp_apply]; rw [hfin_box, finrank_hom_simpleBox]
  have hFaith : F.Faithful := ⟨fun {M N} {f g} hfg ↦ by
    obtain ⟨ι, hι, p, ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox ℂ M
    obtain ⟨κ, hκ, q, ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox ℂ N
    let _ := hι; let _ := hκ
    rw [← cancel_epi eM.inv, ← cancel_mono eN.hom]
    apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    apply hinj_box (p i).1 (q j).1 (p i).2 (q j).2
    simp only [Functor.map_comp, Category.assoc]; rw [hfg]⟩
  have hFull : F.Full := ⟨fun {M N} f ↦ by
    have hsurj : Function.Surjective (F.mapLinearMap ℂ (X := M) (Y := N)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_eq M N).symm).mp
        fun _ _ h ↦ hFaith.map_injective h
    exact ⟨(hsurj f).choose, (hsurj f).choose_spec⟩⟩
  have hsimple_box (S : SimpleClasses A.FullSubcategory) (T : SimpleClasses B.FullSubcategory) :
      Simple (F.obj (deligneBox ℂ S.repr T.repr)) :=
    let _ : Simple (A.ι.obj S.repr ⊗ B.ι.obj T.repr) :=
      simple_tensor_of_trivial_inter A B hinter S.repr T.repr
    Simple.of_iso (deligneTensorFunctorObjBoxIso (k := ℂ) A.ι B.ι S.repr T.repr)
  let emb : SimpleClasses A.FullSubcategory × SimpleClasses B.FullSubcategory →
      SimpleClasses C := fun p ↦
    let _ := hsimple_box p.1 p.2
    SimpleClasses.classOf (F.obj (deligneBox ℂ p.1.repr p.2.repr))
  have hinj_emb : Function.Injective emb := by
    rintro ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ hEq
    let _ := hsimple_box S₁ T₁; let _ := hsimple_box S₂ T₂
    dsimp only [emb] at hEq
    obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hEq
    have h1 : Module.finrank ℂ
        (F.obj (deligneBox ℂ S₁.repr T₁.repr) ⟶ F.obj (deligneBox ℂ S₂.repr T₂.repr)) = 1 := by
      rw [(Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq, finrank_hom_simple_simple]; simp
    rw [hfin_box] at h1; split_ifs at h1 with h12; exact Prod.ext h12.1 h12.2
  have hfp_emb (p : SimpleClasses A.FullSubcategory × SimpleClasses B.FullSubcategory) :
      TauCeti.frobeniusPerronDim.{w'} ℂ (emb p).repr =
        TauCeti.frobeniusPerronDim.{w'} ℂ p.1.repr *
          TauCeti.frobeniusPerronDim.{w'} ℂ p.2.repr := by
    let _ := hsimple_box p.1 p.2; dsimp only [emb]
    rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _),
      TauCeti.frobeniusPerronDim_eq_of_iso ℂ (deligneTensorFunctorObjBoxIso (k := ℂ) A.ι B.ι _ _),
      TauCeti.frobeniusPerronDim_tensorObj, frobeniusPerronDim_fullSubcategory_eq A ℂ p.1.repr,
      frobeniusPerronDim_fullSubcategory_eq B ℂ p.2.repr]; rfl
  have hsum_img :
      ∑ U ∈ Finset.univ.image emb, TauCeti.frobeniusPerronDim.{w'} ℂ U.repr ^ 2 =
        ∑ U : SimpleClasses C, TauCeti.frobeniusPerronDim.{w'} ℂ U.repr ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj_emb h), Fintype.sum_prod_type]
    simp_rw [hfp_emb, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
      ← TauCeti.frobeniusPerronGlobalDim_def]
    rw [hd₁, hd₂, ← Nat.cast_mul, hprod]
  have hsum_sdiff :
      ∑ U ∈ Finset.univ \ Finset.univ.image emb,
        TauCeti.frobeniusPerronDim.{w'} ℂ U.repr ^ 2 = 0 := by
    have hs := (Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image emb))
      (f := fun U : SimpleClasses C ↦ TauCeti.frobeniusPerronDim.{w'} ℂ U.repr ^ 2)).symm
    linarith
  have hsurj : Function.Surjective emb := fun U ↦ by
    by_contra hU
    have hmem : U ∈ Finset.univ \ Finset.univ.image emb :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ U, by simpa [Finset.mem_image] using hU⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun V _ ↦ sq_nonneg _).mp hsum_sdiff U hmem
    have hpos_U : 0 < TauCeti.frobeniusPerronDim.{w'} ℂ U.repr ^ 2 :=
      sq_pos_of_pos (TauCeti.frobeniusPerronDim_pos_of_simple ℂ U.repr)
    linarith
  have hEss : F.EssSurj := ⟨fun X ↦ by
    obtain ⟨ι, hι, g, hg, _, ⟨eX⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι; let _ := hg
    have hex (i : ι) : ∃ p : SimpleClasses A.FullSubcategory × SimpleClasses B.FullSubcategory,
        Nonempty (F.obj (deligneBox ℂ p.1.repr p.2.repr) ≅ g i) := by
      obtain ⟨p, hp⟩ := hsurj (SimpleClasses.classOf (g i))
      let _ := hsimple_box p.1 p.2
      exact ⟨p, (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hp⟩
    choose p hp using hex
    let fM : ι → DeligneProd ℂ A.FullSubcategory B.FullSubcategory :=
      fun i ↦ deligneBox ℂ (p i).1.repr (p i).2.repr
    exact ⟨⨁ fM, ⟨F.mapBiproduct fM ≪≫ biproduct.mapIso (fun i ↦ (hp i).some) ≪≫ eX.symm⟩⟩⟩
  let _ : F.IsEquivalence := { }
  exact ⟨F.asEquivalence, rfl, (inferInstance : F.Additive), (inferInstance : Functor.Linear ℂ F),
    (inferInstance : F.Braided), trivial⟩

end CoprimeDeligneSplitting

end PaperLib.CategoryTheory
