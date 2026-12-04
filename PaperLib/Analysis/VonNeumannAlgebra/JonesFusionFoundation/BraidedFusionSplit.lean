/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.BraidedFusionPivotal
public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.FusionCategory.ModularFactorization
public import PaperLib.CategoryTheory.FusionCategory.PointedConjClasses
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow

/-!
# DGNO Nilpotency Permanence and Prime-Primary Splitting of Braided Fusion Categories

This module establishes the Drinfeld–Gelaki–Nikshych–Ostrik nilpotency permanence and
prime-primary splitting theorems for braided fusion categories over `ℂ` under standard Lean axioms:

1. **Nilpotency permanence**: every pointed complex fusion category is nilpotent, and a Deligne
   tensor product `DeligneProd ℂ C₁ C₂` is nilpotent if and only if both factors `C₁` and `C₂`
   are nilpotent.
2. **Unconditional pointed braided prime-primary splitting**: any pointed braided complex fusion
   category of global dimension `p ^ a * M` (`Nat.Prime p`, `Nat.Coprime p M`) — with no
   modularity or ambient pivotal assumption — splits via `deligneTensorFunctor` as a braided
   `ℂ`-linear strong monoidal Deligne product of its `p`-primary and coprime-order subcategories.
3. **Modular nilpotent prime-primary splitting**: in any pseudo-unitary modular nilpotent fusion
   category of dimension `p ^ a * M`, Müger factorization yields braided pivotal `ℂ`-linear
   prime-primary splittings from a modular `p`-fusion subcategory or a coprime pointed subgroup.
4. **Non-degenerate positive and sharpness witnesses**: `PointedGradedVec ℂ (Multiplicative
   (ZMod 6))` splits unconditionally as `2 * 3` and acquires its unique positive spherical pivotal
   structure, while `Multiplicative (ZMod 4)` demonstrates sharpness of coprimality.

## Main declarations

* `PaperLib.CategoryTheory.isNilpotentFusion_of_isPointedFusion`,
  `PaperLib.CategoryTheory.isNilpotentFusion_deligneProd_iff`: nilpotency of pointed categories
  and Deligne-product permanence.
* `PaperLib.CategoryTheory.pPrimaryInvertibleSubgroup`,
  `PaperLib.CategoryTheory.coprimeOrderInvertibleSubgroup`,
  `PaperLib.CategoryTheory.pointedBraided_pPrimary_centralizes_coprime`,
  `PaperLib.CategoryTheory.pointedBraidedPrimeSplitEquiv`,
  `PaperLib.CategoryTheory.pointedBraided_prime_split`:
  unconditional DGNO prime-primary splitting for pointed braided fusion categories.
* `PaperLib.CategoryTheory.modularNilpotent_prime_split_of_modular_pSubcat`,
  `PaperLib.CategoryTheory.modularNilpotent_prime_split_of_coprime_pointed`:
  modular nilpotent prime-primary splittings via Müger factorization.
-/

public section

noncomputable section

open CategoryTheory Category Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject

namespace PaperLib.CategoryTheory

universe w v u u₁ v₁ u₂ v₂

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma isIso_of_ne_zero_between_simples' {C : Type u} [Category.{v} C] [Abelian C]
    {A B : C} [Simple A] [Simple B] {f : A ⟶ B} (hf : f ≠ 0) : IsIso f := by
  have _ : Mono f := mono_of_ne_zero_from_simple hf
  exact (Simple.mono_isIso_iff_nonzero f).mpr hf

/-! ### 1. DGNO Nilpotency Permanence -/

section NilpotencyPermanence

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)]

/-- Every pointed complex fusion category is nilpotent (its adjoint subcategory is trivial). -/
theorem isNilpotentFusion_of_isPointedFusion [EssentiallySmall.{w} C]
    [Finite (SimpleClasses C)] (hPt : IsPointedFusion.{w} ℂ C) :
    IsNilpotentFusion C := by
  rw [isNilpotentFusion_iff]
  refine ⟨1, ?_⟩
  rw [upperCentralSeriesSimpleSet_one]
  ext U
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU ▸ SimpleClasses.isAdjoint_classOf_unit⟩
  induction hU with
  | of_tensor_rightDual S U f hf =>
    obtain ⟨e⟩ := (isInvertibleSimpleClass_iff_nonempty_iso_unit ℂ S).mp (hPt S)
    have hne : f ≫ e.hom ≠ 0 := fun h0 ↦ hf ((cancel_mono e.hom).mp (by simpa using h0))
    have _ : IsIso (f ≫ e.hom) := isIso_of_ne_zero_between_simples' hne
    rw [← SimpleClasses.classOf_repr U]
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso (f ≫ e.hom)⟩
  | of_tensor U₁ U₂ U f _ _ hf ih₁ ih₂ =>
    subst ih₁; subst ih₂
    let e : (SimpleClasses.classOf (𝟙_ C)).repr ⊗ (SimpleClasses.classOf (𝟙_ C)).repr ≅ 𝟙_ C :=
      tensorIso (SimpleClasses.classOfReprIso (𝟙_ C)) (SimpleClasses.classOfReprIso (𝟙_ C)) ≪≫
        λ_ (𝟙_ C)
    have hne : f ≫ e.hom ≠ 0 := fun h0 ↦ hf ((cancel_mono e.hom).mp (by simpa using h0))
    have _ : IsIso (f ≫ e.hom) := isIso_of_ne_zero_between_simples' hne
    rw [← SimpleClasses.classOf_repr U]
    exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨asIso (f ≫ e.hom)⟩

section DeligneNilpotency

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁]
  [IsFiniteSemisimpleCategory C₁] [∀ X Y : C₁, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C₁)] [EssentiallySmall.{w} C₁] [Finite (SimpleClasses C₁)]
variable {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂]
  [IsFiniteSemisimpleCategory C₂] [∀ X Y : C₂, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C₂)] [EssentiallySmall.{w} C₂] [Finite (SimpleClasses C₂)]

omit [RigidCategory C₁] [EssentiallySmall.{w} C₁] [RigidCategory C₂] [EssentiallySmall.{w} C₂] in
private lemma deligneSimpleClassesEquiv_unit :
    deligneSimpleClassesEquiv ℂ
        (SimpleClasses.classOf (𝟙_ C₁), SimpleClasses.classOf (𝟙_ C₂)) =
      SimpleClasses.classOf (𝟙_ (DeligneProd ℂ C₁ C₂)) := by
  rw [deligneSimpleClassesEquiv_apply, SimpleClasses.classOf_eq_iff_nonempty_iso]
  exact ⟨deligneBoxIso ℂ (SimpleClasses.classOfReprIso (𝟙_ C₁))
    (SimpleClasses.classOfReprIso (𝟙_ C₂)) ≪≫ (deligneBoxUnitIso ℂ).symm⟩

omit [EssentiallySmall.{w} C₁] [EssentiallySmall.{w} C₂] in
private lemma deligneSimpleClassesEquiv_dual (S : SimpleClasses C₁) (T : SimpleClasses C₂) :
    (deligneSimpleClassesEquiv ℂ (S, T)).dual = deligneSimpleClassesEquiv ℂ (S.dual, T.dual) := by
  classical
  have h1 : fusionCoeff ℂ (deligneSimpleClassesEquiv ℂ (S.dual, T.dual))
      (deligneSimpleClassesEquiv ℂ (S, T))
      (SimpleClasses.classOf (𝟙_ (DeligneProd ℂ C₁ C₂))) = 1 := by
    rw [← deligneSimpleClassesEquiv_unit, fusionCoeff_deligneProd,
      fusionCoeff_classOf_unit, fusionCoeff_classOf_unit]
    simp
  rw [fusionCoeff_classOf_unit] at h1
  split_ifs at h1 with heq
  exact heq.symm

omit [RigidCategory C₁] [Simple (𝟙_ C₁)] [EssentiallySmall.{w} C₁]
  [RigidCategory C₂] [Simple (𝟙_ C₂)] [EssentiallySmall.{w} C₂] in
private lemma deligne_exists_nonzero_to_tensor_iff
    (S₁ S₂ S₃ : SimpleClasses C₁) (T₁ T₂ T₃ : SimpleClasses C₂) :
    (∃ f : (deligneSimpleClassesEquiv ℂ (S₃, T₃)).repr ⟶
          (deligneSimpleClassesEquiv ℂ (S₁, T₁)).repr ⊗
            (deligneSimpleClassesEquiv ℂ (S₂, T₂)).repr, f ≠ 0) ↔
      (∃ f₁ : S₃.repr ⟶ S₁.repr ⊗ S₂.repr, f₁ ≠ 0) ∧
        (∃ f₂ : T₃.repr ⟶ T₁.repr ⊗ T₂.repr, f₂ ≠ 0) := by
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := ℂ),
    ← Module.finrank_pos_iff_exists_ne_zero (R := ℂ),
    ← Module.finrank_pos_iff_exists_ne_zero (R := ℂ),
    ← fusionCoeff_eq_finrank_hom ℂ, ← fusionCoeff_eq_finrank_hom ℂ,
    ← fusionCoeff_eq_finrank_hom ℂ, fusionCoeff_deligneProd]
  exact ⟨fun h ↦ ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩,
    fun ⟨h1, h2⟩ ↦ Nat.mul_pos h1 h2⟩

omit [EssentiallySmall.{w} C₁] [EssentiallySmall.{w} C₂] in
private lemma deligne_exists_nonzero_to_tensor_rightDual_iff
    (S U : SimpleClasses C₁) (T V : SimpleClasses C₂) :
    (∃ f : (deligneSimpleClassesEquiv ℂ (U, V)).repr ⟶
          (deligneSimpleClassesEquiv ℂ (S, T)).repr ⊗
            (deligneSimpleClassesEquiv ℂ (S, T)).reprᘁ, f ≠ 0) ↔
      (∃ f₁ : U.repr ⟶ S.repr ⊗ S.reprᘁ, f₁ ≠ 0) ∧
        (∃ f₂ : V.repr ⟶ T.repr ⊗ T.reprᘁ, f₂ ≠ 0) := by
  have heq : (deligneSimpleClassesEquiv ℂ (S, T)).dual.repr ≅
      (deligneSimpleClassesEquiv ℂ (S.dual, T.dual)).repr :=
    eqToIso (congrArg SimpleClasses.repr (deligneSimpleClassesEquiv_dual S T))
  have hiso : (deligneSimpleClassesEquiv ℂ (S, T)).repr ⊗
        (deligneSimpleClassesEquiv ℂ (S, T)).reprᘁ ≅
      (deligneSimpleClassesEquiv ℂ (S, T)).repr ⊗
        (deligneSimpleClassesEquiv ℂ (S.dual, T.dual)).repr :=
    whiskerLeftIso _ ((SimpleClasses.dualReprIso _).symm ≪≫ heq)
  have hiso₁ : S.repr ⊗ S.reprᘁ ≅ S.repr ⊗ S.dual.repr :=
    whiskerLeftIso _ (SimpleClasses.dualReprIso S).symm
  have hiso₂ : T.repr ⊗ T.reprᘁ ≅ T.repr ⊗ T.dual.repr :=
    whiskerLeftIso _ (SimpleClasses.dualReprIso T).symm
  have h0 : (∃ f : (deligneSimpleClassesEquiv ℂ (U, V)).repr ⟶
        (deligneSimpleClassesEquiv ℂ (S, T)).repr ⊗
          (deligneSimpleClassesEquiv ℂ (S, T)).reprᘁ, f ≠ 0) ↔
      (∃ f : (deligneSimpleClassesEquiv ℂ (U, V)).repr ⟶
        (deligneSimpleClassesEquiv ℂ (S, T)).repr ⊗
          (deligneSimpleClassesEquiv ℂ (S.dual, T.dual)).repr, f ≠ 0) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨f ≫ hiso.hom,
      fun h0 ↦ hf ((cancel_mono hiso.hom).mp (h0.trans zero_comp.symm))⟩,
     fun ⟨g, hg⟩ ↦ ⟨g ≫ hiso.inv,
       fun h0 ↦ hg ((cancel_mono hiso.inv).mp (h0.trans zero_comp.symm))⟩⟩
  have h1 : (∃ f₁ : U.repr ⟶ S.repr ⊗ S.reprᘁ, f₁ ≠ 0) ↔
      (∃ f₁ : U.repr ⟶ S.repr ⊗ S.dual.repr, f₁ ≠ 0) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨f ≫ hiso₁.hom,
        fun h0 ↦ hf ((cancel_mono hiso₁.hom).mp (h0.trans zero_comp.symm))⟩,
     fun ⟨g, hg⟩ ↦ ⟨g ≫ hiso₁.inv,
        fun h0 ↦ hg ((cancel_mono hiso₁.inv).mp (h0.trans zero_comp.symm))⟩⟩
  have h2 : (∃ f₂ : V.repr ⟶ T.repr ⊗ T.reprᘁ, f₂ ≠ 0) ↔
      (∃ f₂ : V.repr ⟶ T.repr ⊗ T.dual.repr, f₂ ≠ 0) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨f ≫ hiso₂.hom,
        fun h0 ↦ hf ((cancel_mono hiso₂.hom).mp (h0.trans zero_comp.symm))⟩,
     fun ⟨g, hg⟩ ↦ ⟨g ≫ hiso₂.inv,
        fun h0 ↦ hg ((cancel_mono hiso₂.inv).mp (h0.trans zero_comp.symm))⟩⟩
  rw [h0, h1, h2]
  exact deligne_exists_nonzero_to_tensor_iff S S.dual U T T.dual V

omit [Linear ℂ C₁] [MonoidalLinear ℂ C₁] [∀ X Y : C₁, FiniteDimensional ℂ (X ⟶ Y)]
  [EssentiallySmall.{w} C₁] [Finite (SimpleClasses C₁)] in
private lemma unit_mem_upperCentralSeriesSimpleSet (n : ℕ) :
    SimpleClasses.classOf (𝟙_ C₁) ∈ upperCentralSeriesSimpleSet C₁ n := by
  have hsub := instIsFusionSubcategoryUpperCentralSeries (C := C₁) n
  exact (isFusionSubcategory_simpleSetObjProp_iff _).mp hsub |>.1

omit [EssentiallySmall.{w} C₁] [EssentiallySmall.{w} C₂] in
private lemma upperCentralSeriesSimpleSet_deligneProd (n : ℕ)
    (S : SimpleClasses C₁) (T : SimpleClasses C₂) :
    deligneSimpleClassesEquiv ℂ (S, T) ∈
        upperCentralSeriesSimpleSet (DeligneProd ℂ C₁ C₂) n ↔
      S ∈ upperCentralSeriesSimpleSet C₁ n ∧ T ∈ upperCentralSeriesSimpleSet C₂ n := by
  induction n generalizing S T with
  | zero =>
    simp [upperCentralSeriesSimpleSet_zero]
  | succ n ih =>
    simp only [upperCentralSeriesSimpleSet_succ, mem_adjointSimpleClosure_iff]
    constructor
    · intro h
      generalize hW : deligneSimpleClassesEquiv ℂ (S, T) = W at h
      induction h generalizing S T with
      | of_tensor_rightDual X W hX f hf =>
        subst hW
        obtain ⟨⟨S₀, T₀⟩, rfl⟩ := (deligneSimpleClassesEquiv ℂ).surjective X
        obtain ⟨hS₀, hT₀⟩ := (ih S₀ T₀).mp hX
        obtain ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ :=
          (deligne_exists_nonzero_to_tensor_rightDual_iff S₀ S T₀ T).mp ⟨f, hf⟩
        exact ⟨AdjointSimpleClosurePred.of_tensor_rightDual S₀ S hS₀ f₁ hf₁,
          AdjointSimpleClosurePred.of_tensor_rightDual T₀ T hT₀ f₂ hf₂⟩
      | of_tensor W₁ W₂ W f _ _ hf ih₁ ih₂ =>
        subst hW
        obtain ⟨⟨S₁, T₁⟩, rfl⟩ := (deligneSimpleClassesEquiv ℂ).surjective W₁
        obtain ⟨⟨S₂, T₂⟩, rfl⟩ := (deligneSimpleClassesEquiv ℂ).surjective W₂
        obtain ⟨hS₁, hT₁⟩ := ih₁ S₁ T₁ rfl
        obtain ⟨hS₂, hT₂⟩ := ih₂ S₂ T₂ rfl
        obtain ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ :=
          (deligne_exists_nonzero_to_tensor_iff S₁ S₂ S T₁ T₂ T).mp ⟨f, hf⟩
        exact ⟨AdjointSimpleClosurePred.of_tensor S₁ S₂ S f₁ hS₁ hS₂ hf₁,
          AdjointSimpleClosurePred.of_tensor T₁ T₂ T f₂ hT₁ hT₂ hf₂⟩
    · rintro ⟨hS, hT⟩
      have hex_unit_dual₁ :
          ∃ f : (SimpleClasses.classOf (𝟙_ C₁)).repr ⟶
              (SimpleClasses.classOf (𝟙_ C₁)).repr ⊗ (SimpleClasses.classOf (𝟙_ C₁)).reprᘁ,
            f ≠ 0 := by
        let X₁ := (SimpleClasses.classOf (𝟙_ C₁)).repr
        let e := SimpleClasses.classOfReprIso (𝟙_ C₁)
        refine ⟨e.hom ≫ η_ X₁ X₁ᘁ, fun h0 ↦ ?_⟩
        have hη0 : η_ X₁ X₁ᘁ = 0 := (cancel_epi e.hom).mp (h0.trans comp_zero.symm)
        have hz : (λ_ X₁).inv ≫ (η_ X₁ X₁ᘁ ▷ X₁ ≫ (α_ X₁ X₁ᘁ X₁).hom ≫ X₁ ◁ ε_ X₁ X₁ᘁ) ≫
            (ρ_ X₁).hom = 𝟙 X₁ := by
          rw [ExactPairing.evaluation_coevaluation]; simp
        have hid0 : 𝟙 X₁ = 0 := by simpa [hη0] using hz.symm
        exact Simple.not_isZero X₁
          ⟨fun Y ↦ ⟨{ default := 0, uniq :=
            fun g ↦ by rw [← Category.id_comp g, hid0, zero_comp] }⟩,
           fun Y ↦ ⟨{ default := 0, uniq :=
             fun g ↦ by rw [← Category.comp_id g, hid0, comp_zero] }⟩⟩
      have hex_unit_dual₂ :
          ∃ f : (SimpleClasses.classOf (𝟙_ C₂)).repr ⟶
              (SimpleClasses.classOf (𝟙_ C₂)).repr ⊗ (SimpleClasses.classOf (𝟙_ C₂)).reprᘁ,
            f ≠ 0 := by
        let X₂ := (SimpleClasses.classOf (𝟙_ C₂)).repr
        let e := SimpleClasses.classOfReprIso (𝟙_ C₂)
        refine ⟨e.hom ≫ η_ X₂ X₂ᘁ, fun h0 ↦ ?_⟩
        have hη0 : η_ X₂ X₂ᘁ = 0 := (cancel_epi e.hom).mp (h0.trans comp_zero.symm)
        have hz : (λ_ X₂).inv ≫ (η_ X₂ X₂ᘁ ▷ X₂ ≫ (α_ X₂ X₂ᘁ X₂).hom ≫ X₂ ◁ ε_ X₂ X₂ᘁ) ≫
            (ρ_ X₂).hom = 𝟙 X₂ := by
          rw [ExactPairing.evaluation_coevaluation]; simp
        have hid0 : 𝟙 X₂ = 0 := by simpa [hη0] using hz.symm
        exact Simple.not_isZero X₂
          ⟨fun Y ↦ ⟨{ default := 0, uniq :=
            fun g ↦ by rw [← Category.id_comp g, hid0, zero_comp] }⟩,
           fun Y ↦ ⟨{ default := 0, uniq :=
             fun g ↦ by rw [← Category.comp_id g, hid0, comp_zero] }⟩⟩
      have hex_unit_unit₁ :
          ∃ f : (SimpleClasses.classOf (𝟙_ C₁)).repr ⟶
              (SimpleClasses.classOf (𝟙_ C₁)).repr ⊗ (SimpleClasses.classOf (𝟙_ C₁)).repr,
            f ≠ 0 := by
        let e := (SimpleClasses.classOfReprIso (𝟙_ C₁)) ≪≫ (λ_ (𝟙_ C₁)).symm ≪≫
          tensorIso (SimpleClasses.classOfReprIso (𝟙_ C₁)).symm
            (SimpleClasses.classOfReprIso (𝟙_ C₁)).symm
        refine ⟨e.hom, fun h0 ↦ ?_⟩
        have hid0 : 𝟙 (SimpleClasses.classOf (𝟙_ C₁)).repr = 0 := by
          simpa [h0] using e.hom_inv_id.symm
        exact Simple.not_isZero (SimpleClasses.classOf (𝟙_ C₁)).repr
          ⟨fun Y ↦ ⟨{ default := 0, uniq :=
            fun g ↦ by rw [← Category.id_comp g, hid0, zero_comp] }⟩,
           fun Y ↦ ⟨{ default := 0, uniq :=
             fun g ↦ by rw [← Category.comp_id g, hid0, comp_zero] }⟩⟩
      have hex_unit_unit₂ :
          ∃ f : (SimpleClasses.classOf (𝟙_ C₂)).repr ⟶
              (SimpleClasses.classOf (𝟙_ C₂)).repr ⊗ (SimpleClasses.classOf (𝟙_ C₂)).repr,
            f ≠ 0 := by
        let e := (SimpleClasses.classOfReprIso (𝟙_ C₂)) ≪≫ (λ_ (𝟙_ C₂)).symm ≪≫
          tensorIso (SimpleClasses.classOfReprIso (𝟙_ C₂)).symm
            (SimpleClasses.classOfReprIso (𝟙_ C₂)).symm
        refine ⟨e.hom, fun h0 ↦ ?_⟩
        have hid0 : 𝟙 (SimpleClasses.classOf (𝟙_ C₂)).repr = 0 := by
          simpa [h0] using e.hom_inv_id.symm
        exact Simple.not_isZero (SimpleClasses.classOf (𝟙_ C₂)).repr
          ⟨fun Y ↦ ⟨{ default := 0, uniq :=
            fun g ↦ by rw [← Category.id_comp g, hid0, zero_comp] }⟩,
           fun Y ↦ ⟨{ default := 0, uniq :=
             fun g ↦ by rw [← Category.comp_id g, hid0, comp_zero] }⟩⟩
      have hleft :
          AdjointSimpleClosurePred (upperCentralSeriesSimpleSet (DeligneProd ℂ C₁ C₂) n)
            (deligneSimpleClassesEquiv ℂ (S, SimpleClasses.classOf (𝟙_ C₂))) := by
        induction hS with
        | of_tensor_rightDual S₀ U hS₀ f hf =>
          obtain ⟨g, hg⟩ :=
            (deligne_exists_nonzero_to_tensor_rightDual_iff S₀ U
              (SimpleClasses.classOf (𝟙_ C₂)) (SimpleClasses.classOf (𝟙_ C₂))).mpr
              ⟨⟨f, hf⟩, hex_unit_dual₂⟩
          exact AdjointSimpleClosurePred.of_tensor_rightDual
            (deligneSimpleClassesEquiv ℂ (S₀, SimpleClasses.classOf (𝟙_ C₂)))
            (deligneSimpleClassesEquiv ℂ (U, SimpleClasses.classOf (𝟙_ C₂)))
            ((ih S₀ (SimpleClasses.classOf (𝟙_ C₂))).mpr
              ⟨hS₀, unit_mem_upperCentralSeriesSimpleSet n⟩) g hg
        | of_tensor U₁ U₂ U f _ _ hf ih₁ ih₂ =>
          obtain ⟨g, hg⟩ :=
            (deligne_exists_nonzero_to_tensor_iff U₁ U₂ U
              (SimpleClasses.classOf (𝟙_ C₂)) (SimpleClasses.classOf (𝟙_ C₂))
              (SimpleClasses.classOf (𝟙_ C₂))).mpr ⟨⟨f, hf⟩, hex_unit_unit₂⟩
          exact AdjointSimpleClosurePred.of_tensor _ _ _ g ih₁ ih₂ hg
      have hright :
          AdjointSimpleClosurePred (upperCentralSeriesSimpleSet (DeligneProd ℂ C₁ C₂) n)
            (deligneSimpleClassesEquiv ℂ (SimpleClasses.classOf (𝟙_ C₁), T)) := by
        induction hT with
        | of_tensor_rightDual T₀ V hT₀ f hf =>
          obtain ⟨g, hg⟩ :=
            (deligne_exists_nonzero_to_tensor_rightDual_iff
              (SimpleClasses.classOf (𝟙_ C₁)) (SimpleClasses.classOf (𝟙_ C₁)) T₀ V).mpr
              ⟨hex_unit_dual₁, ⟨f, hf⟩⟩
          exact AdjointSimpleClosurePred.of_tensor_rightDual
            (deligneSimpleClassesEquiv ℂ (SimpleClasses.classOf (𝟙_ C₁), T₀))
            (deligneSimpleClassesEquiv ℂ (SimpleClasses.classOf (𝟙_ C₁), V))
            ((ih (SimpleClasses.classOf (𝟙_ C₁)) T₀).mpr
              ⟨unit_mem_upperCentralSeriesSimpleSet n, hT₀⟩) g hg
        | of_tensor V₁ V₂ V f _ _ hf ih₁ ih₂ =>
          obtain ⟨g, hg⟩ :=
            (deligne_exists_nonzero_to_tensor_iff
              (SimpleClasses.classOf (𝟙_ C₁)) (SimpleClasses.classOf (𝟙_ C₁))
              (SimpleClasses.classOf (𝟙_ C₁)) V₁ V₂ V).mpr ⟨hex_unit_unit₁, ⟨f, hf⟩⟩
          exact AdjointSimpleClosurePred.of_tensor _ _ _ g ih₁ ih₂ hg
      have hex_S : ∃ f : S.repr ⟶ S.repr ⊗ (SimpleClasses.classOf (𝟙_ C₁)).repr, f ≠ 0 := by
        let e : S.repr ≅ S.repr ⊗ (SimpleClasses.classOf (𝟙_ C₁)).repr :=
          (ρ_ S.repr).symm ≪≫ whiskerLeftIso S.repr (SimpleClasses.classOfReprIso (𝟙_ C₁)).symm
        refine ⟨e.hom, fun h0 ↦ ?_⟩
        have hid0 : 𝟙 S.repr = 0 := by simpa [h0] using e.hom_inv_id.symm
        exact Simple.not_isZero S.repr
          ⟨fun Y ↦ ⟨{ default := 0, uniq :=
            fun g ↦ by rw [← Category.id_comp g, hid0, zero_comp] }⟩,
           fun Y ↦ ⟨{ default := 0, uniq :=
             fun g ↦ by rw [← Category.comp_id g, hid0, comp_zero] }⟩⟩
      have hex_T : ∃ f : T.repr ⟶ (SimpleClasses.classOf (𝟙_ C₂)).repr ⊗ T.repr, f ≠ 0 := by
        let e : T.repr ≅ (SimpleClasses.classOf (𝟙_ C₂)).repr ⊗ T.repr :=
          (λ_ T.repr).symm ≪≫ whiskerRightIso (SimpleClasses.classOfReprIso (𝟙_ C₂)).symm T.repr
        refine ⟨e.hom, fun h0 ↦ ?_⟩
        have hid0 : 𝟙 T.repr = 0 := by simpa [h0] using e.hom_inv_id.symm
        exact Simple.not_isZero T.repr
          ⟨fun Y ↦ ⟨{ default := 0, uniq :=
            fun g ↦ by rw [← Category.id_comp g, hid0, zero_comp] }⟩,
           fun Y ↦ ⟨{ default := 0, uniq :=
             fun g ↦ by rw [← Category.comp_id g, hid0, comp_zero] }⟩⟩
      obtain ⟨g, hg⟩ :=
        (deligne_exists_nonzero_to_tensor_iff S (SimpleClasses.classOf (𝟙_ C₁)) S
          (SimpleClasses.classOf (𝟙_ C₂)) T T).mpr ⟨hex_S, hex_T⟩
      exact AdjointSimpleClosurePred.of_tensor _ _ _ g hleft hright hg

omit [Linear ℂ C₁] [MonoidalLinear ℂ C₁] [∀ X Y : C₁, FiniteDimensional ℂ (X ⟶ Y)]
  [EssentiallySmall.{w} C₁] [Finite (SimpleClasses C₁)] in
private lemma upperCentralSeriesSimpleSet_antitone {m n : ℕ} (h : m ≤ n) :
    upperCentralSeriesSimpleSet C₁ n ⊆ upperCentralSeriesSimpleSet C₁ m := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    intro S hS
    rw [upperCentralSeriesSimpleSet_succ] at hS
    exact ih (adjointSimpleClosure_subset (J := upperCentralSeriesSimpleSet C₁ k) hS)

omit [EssentiallySmall.{w} C₁] [EssentiallySmall.{w} C₂] in
/-- **DGNO Deligne-product nilpotency permanence**: `DeligneProd ℂ C₁ C₂` is nilpotent iff both
`C₁` and `C₂` are nilpotent. -/
theorem isNilpotentFusion_deligneProd_iff :
    IsNilpotentFusion (DeligneProd ℂ C₁ C₂) ↔ IsNilpotentFusion C₁ ∧ IsNilpotentFusion C₂ := by
  rw [isNilpotentFusion_iff, isNilpotentFusion_iff, isNilpotentFusion_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨⟨n, ?_⟩, ⟨n, ?_⟩⟩
    · ext S
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hS
        have hmem : deligneSimpleClassesEquiv ℂ (S, SimpleClasses.classOf (𝟙_ C₂)) ∈
            upperCentralSeriesSimpleSet (DeligneProd ℂ C₁ C₂) n :=
          (upperCentralSeriesSimpleSet_deligneProd n S _).mpr
            ⟨hS, unit_mem_upperCentralSeriesSimpleSet n⟩
        rw [hn, Set.mem_singleton_iff, ← deligneSimpleClassesEquiv_unit] at hmem
        exact congrArg _root_.Prod.fst ((deligneSimpleClassesEquiv ℂ).injective hmem)
      · rintro rfl; exact unit_mem_upperCentralSeriesSimpleSet n
    · ext T
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hT
        have hmem : deligneSimpleClassesEquiv ℂ (SimpleClasses.classOf (𝟙_ C₁), T) ∈
            upperCentralSeriesSimpleSet (DeligneProd ℂ C₁ C₂) n :=
          (upperCentralSeriesSimpleSet_deligneProd n _ T).mpr
            ⟨unit_mem_upperCentralSeriesSimpleSet n, hT⟩
        rw [hn, Set.mem_singleton_iff, ← deligneSimpleClassesEquiv_unit] at hmem
        exact congrArg _root_.Prod.snd ((deligneSimpleClassesEquiv ℂ).injective hmem)
      · rintro rfl; exact unit_mem_upperCentralSeriesSimpleSet n
  · rintro ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    refine ⟨max n₁ n₂, ?_⟩
    ext W
    obtain ⟨⟨S, T⟩, rfl⟩ := (deligneSimpleClassesEquiv ℂ).surjective W
    rw [upperCentralSeriesSimpleSet_deligneProd, Set.mem_singleton_iff,
      ← deligneSimpleClassesEquiv_unit, (deligneSimpleClassesEquiv ℂ).injective.eq_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hS, hT⟩
      have hS1 := upperCentralSeriesSimpleSet_antitone (le_max_left n₁ n₂) hS
      have hT2 := upperCentralSeriesSimpleSet_antitone (le_max_right n₁ n₂) hT
      rw [hn₁, Set.mem_singleton_iff] at hS1
      rw [hn₂, Set.mem_singleton_iff] at hT2
      exact ⟨hS1, hT2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨unit_mem_upperCentralSeriesSimpleSet _, unit_mem_upperCentralSeriesSimpleSet _⟩

end DeligneNilpotency

end NilpotencyPermanence

/-! ### 2. Unconditional DGNO Prime-Primary Splitting of Pointed Braided Fusion Categories -/

section PointedBraidedPrimeSplit

/-- The `p`-primary subgroup `{ g | g ^ (p ^ a) = 1 }` of `InvertibleSimpleClasses ℂ C`. -/
def pPrimaryInvertibleSubgroup (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] (p a : ℕ) :
    Subgroup (InvertibleSimpleClasses.{w} ℂ C) where
  carrier := { g | g ^ (p ^ a) = 1 }
  mul_mem' {x y} hx hy := by
    change x ^ (p ^ a) = 1 at hx; change y ^ (p ^ a) = 1 at hy
    change (x * y) ^ (p ^ a) = 1; rw [mul_pow, hx, hy, mul_one]
  one_mem' := one_pow _
  inv_mem' {x} hx := by
    change x ^ (p ^ a) = 1 at hx
    change (x⁻¹) ^ (p ^ a) = 1; rw [inv_pow, hx, inv_one]

/-- The coprime-order subgroup `{ g | g ^ M = 1 }` of `InvertibleSimpleClasses ℂ C`. -/
def coprimeOrderInvertibleSubgroup (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] (M : ℕ) :
    Subgroup (InvertibleSimpleClasses.{w} ℂ C) where
  carrier := { g | g ^ M = 1 }
  mul_mem' {x y} hx hy := by
    change x ^ M = 1 at hx; change y ^ M = 1 at hy
    change (x * y) ^ M = 1; rw [mul_pow, hx, hy, mul_one]
  one_mem' := one_pow _
  inv_mem' {x} hx := by
    change x ^ M = 1 at hx
    change (x⁻¹) ^ M = 1; rw [inv_pow, hx, inv_one]

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]

/-- Membership in `pPrimaryInvertibleSubgroup`. -/
@[simp]
theorem mem_pPrimaryInvertibleSubgroup (p a : ℕ) (g : InvertibleSimpleClasses.{w} ℂ C) :
    g ∈ pPrimaryInvertibleSubgroup.{w} C p a ↔ g ^ (p ^ a) = 1 := Iff.rfl

/-- Membership in `coprimeOrderInvertibleSubgroup`. -/
@[simp]
theorem mem_coprimeOrderInvertibleSubgroup (M : ℕ) (g : InvertibleSimpleClasses.{w} ℂ C) :
    g ∈ coprimeOrderInvertibleSubgroup.{w} C M ↔ g ^ M = 1 := Iff.rfl

private def doubleBraidingScalar (g h : InvertibleSimpleClasses.{w} ℂ C) : ℂ :=
  let _ : Simple (g.1.repr ⊗ h.1.repr) := simple_tensorObj_of_isInvertibleSimpleClass ℂ g.2 h.2
  endAlgEquivOfSimple ℂ (g.1.repr ⊗ h.1.repr)
    (End.of ((β_ g.1.repr h.1.repr).hom ≫ (β_ h.1.repr g.1.repr).hom))

private lemma doubleBraiding_eq_smul (g h : InvertibleSimpleClasses.{w} ℂ C) :
    (β_ g.1.repr h.1.repr).hom ≫ (β_ h.1.repr g.1.repr).hom =
      doubleBraidingScalar g h • 𝟙 (g.1.repr ⊗ h.1.repr) := by
  let _ : Simple (g.1.repr ⊗ h.1.repr) := simple_tensorObj_of_isInvertibleSimpleClass ℂ g.2 h.2
  exact (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of _)).symm

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
private lemma doubleBraidingScalar_eq_of_iso {X X' Y Y' : C}
    (eX : X ≅ X') (eY : Y ≅ Y') {c : ℂ}
    (hc : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) :
    (β_ X' Y').hom ≫ (β_ Y' X').hom = c • 𝟙 (X' ⊗ Y') := by
  have hnat : (eX.hom ⊗ₘ eY.hom) ≫ (β_ X' Y').hom ≫ (β_ Y' X').hom =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (eX.hom ⊗ₘ eY.hom) := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      Category.assoc]
  rw [hc, Linear.smul_comp, Category.id_comp] at hnat
  have _ : IsIso (eX.hom ⊗ₘ eY.hom) := inferInstance
  rw [← cancel_epi (eX.hom ⊗ₘ eY.hom), hnat, Linear.comp_smul, Category.comp_id]

private lemma doubleBraidingScalar_one_left (h : InvertibleSimpleClasses.{w} ℂ C) :
    doubleBraidingScalar (1 : InvertibleSimpleClasses.{w} ℂ C) h = 1 := by
  let _ : Simple ((1 : InvertibleSimpleClasses.{w} ℂ C).1.repr ⊗ h.1.repr) :=
    simple_tensorObj_of_isInvertibleSimpleClass ℂ (1 : InvertibleSimpleClasses.{w} ℂ C).2 h.2
  have h1 : (β_ (𝟙_ C) h.1.repr).hom ≫ (β_ h.1.repr (𝟙_ C)).hom =
      (1 : ℂ) • 𝟙 (𝟙_ C ⊗ h.1.repr) := by
    rw [one_smul, braiding_tensorUnit_left, braiding_tensorUnit_right]; simp
  have h2 := doubleBraidingScalar_eq_of_iso
    (SimpleClasses.classOfReprIso (𝟙_ C)).symm (Iso.refl _) h1
  have h3 : doubleBraidingScalar (1 : InvertibleSimpleClasses.{w} ℂ C) h •
      𝟙 ((1 : InvertibleSimpleClasses.{w} ℂ C).1.repr ⊗ h.1.repr) =
      (1 : ℂ) • 𝟙 ((1 : InvertibleSimpleClasses.{w} ℂ C).1.repr ⊗ h.1.repr) :=
    (doubleBraiding_eq_smul 1 h).symm.trans h2
  have hsc : endAlgEquivOfSimple ℂ _ (End.of (doubleBraidingScalar 1 h • 𝟙 _)) =
      endAlgEquivOfSimple ℂ _ (End.of ((1 : ℂ) • 𝟙 _)) := congrArg _ (congrArg End.of h3)
  rw [(endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl,
    (endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl] at hsc
  exact hsc

private lemma doubleBraidingScalar_comm (g h : InvertibleSimpleClasses.{w} ℂ C) :
    doubleBraidingScalar g h = doubleBraidingScalar h g := by
  let _ : Simple (g.1.repr ⊗ h.1.repr) := simple_tensorObj_of_isInvertibleSimpleClass ℂ g.2 h.2
  have h1 : (β_ g.1.repr h.1.repr).hom ≫ ((β_ h.1.repr g.1.repr).hom ≫ (β_ g.1.repr h.1.repr).hom) =
      doubleBraidingScalar g h • (β_ g.1.repr h.1.repr).hom := by
    rw [← Category.assoc, doubleBraiding_eq_smul, Linear.smul_comp, Category.id_comp]
  rw [doubleBraiding_eq_smul h g, Linear.comp_smul, Category.comp_id] at h1
  have h2 : doubleBraidingScalar h g • 𝟙 (g.1.repr ⊗ h.1.repr) =
      doubleBraidingScalar g h • 𝟙 (g.1.repr ⊗ h.1.repr) := by
    have := congrArg (· ≫ (β_ g.1.repr h.1.repr).inv) h1
    simpa [Linear.smul_comp] using this
  have hsc : endAlgEquivOfSimple ℂ _ (End.of (doubleBraidingScalar h g • 𝟙 _)) =
      endAlgEquivOfSimple ℂ _ (End.of (doubleBraidingScalar g h • 𝟙 _)) :=
    congrArg _ (congrArg End.of h2)
  rw [(endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl,
    (endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl] at hsc
  exact hsc.symm

private lemma doubleBraidingScalar_mul_left (g₁ g₂ h : InvertibleSimpleClasses.{w} ℂ C) :
    doubleBraidingScalar (g₁ * g₂) h =
      doubleBraidingScalar g₁ h * doubleBraidingScalar g₂ h := by
  let _ : Simple ((g₁ * g₂).1.repr ⊗ h.1.repr) :=
    simple_tensorObj_of_isInvertibleSimpleClass ℂ (g₁ * g₂).2 h.2
  have hhex :
      (β_ (g₁.1.repr ⊗ g₂.1.repr) h.1.repr).hom ≫ (β_ h.1.repr (g₁.1.repr ⊗ g₂.1.repr)).hom =
        (doubleBraidingScalar g₁ h * doubleBraidingScalar g₂ h) •
          𝟙 ((g₁.1.repr ⊗ g₂.1.repr) ⊗ h.1.repr) := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      doubleBraiding_eq_smul g₁ h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc, doubleBraiding_eq_smul g₂ h, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Iso.hom_inv_id, smul_smul]
  have htr := doubleBraidingScalar_eq_of_iso (invertibleSimpleClassesMulReprIso ℂ g₁ g₂).symm
    (Iso.refl h.1.repr) hhex
  have heq := (doubleBraiding_eq_smul (g₁ * g₂) h).symm.trans htr
  have hsc : endAlgEquivOfSimple ℂ _ (End.of (doubleBraidingScalar (g₁ * g₂) h • 𝟙 _)) =
      endAlgEquivOfSimple ℂ _
        (End.of ((doubleBraidingScalar g₁ h * doubleBraidingScalar g₂ h) • 𝟙 _)) :=
    congrArg _ (congrArg End.of heq)
  rw [(endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl,
    (endAlgEquivOfSimple_apply_eq_iff _ _).mpr rfl] at hsc
  exact hsc

private lemma doubleBraidingScalar_pow_left (g h : InvertibleSimpleClasses.{w} ℂ C) (n : ℕ) :
    doubleBraidingScalar (g ^ n) h = doubleBraidingScalar g h ^ n := by
  induction n with
  | zero => simp [doubleBraidingScalar_one_left]
  | succ n ih =>
    rw [pow_succ, pow_succ, doubleBraidingScalar_mul_left, ih]

private lemma doubleBraidingScalar_pow_right (g h : InvertibleSimpleClasses.{w} ℂ C) (n : ℕ) :
    doubleBraidingScalar g (h ^ n) = doubleBraidingScalar g h ^ n := by
  rw [doubleBraidingScalar_comm, doubleBraidingScalar_pow_left, doubleBraidingScalar_comm]

private lemma doubleBraidingScalar_eq_one_of_coprime_order {g h : InvertibleSimpleClasses.{w} ℂ C}
    {n m : ℕ} (hg : g ^ n = 1) (hh : h ^ m = 1) (hcop : Nat.Coprime n m) :
    doubleBraidingScalar g h = 1 := by
  have hn : doubleBraidingScalar g h ^ n = 1 := by
    rw [← doubleBraidingScalar_pow_left, hg, doubleBraidingScalar_one_left]
  have hm : doubleBraidingScalar g h ^ m = 1 := by
    rw [← doubleBraidingScalar_pow_right, hh, doubleBraidingScalar_comm,
      doubleBraidingScalar_one_left]
  have hz_ne : doubleBraidingScalar g h ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp at hcop
      · rw [h0, zero_pow hm_pos.ne'] at hm; exact zero_ne_one hm
    · rw [h0, zero_pow hn_pos.ne'] at hn; exact zero_ne_one hn
  let u : ℂˣ := Units.mk0 (doubleBraidingScalar g h) hz_ne
  have hun : u ^ n = 1 := Units.ext (by simpa [u] using hn)
  have hum : u ^ m = 1 := Units.ext (by simpa [u] using hm)
  have hu1 : u = 1 := by
    have hdvd1 : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hun
    have hdvd2 : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hum
    have h1 : orderOf u = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
    exact orderOf_eq_one_iff.mp h1
  exact congrArg Units.val hu1

/-- In any braided complex fusion category, the `p`-primary subgroup `G_p` and the coprime-order
subgroup `G_cop` of `InvertibleSimpleClasses ℂ C` Müger-centralize each other. -/
theorem pointedBraided_pPrimary_centralizes_coprime {p a M : ℕ} (hcop : Nat.Coprime p M)
    (X : (pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a)).FullSubcategory)
    (Y : (pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M)).FullSubcategory) :
    BraidedCentralizes X.obj Y.obj := by
  have hsimple : ∀ (S T : C) [Simple S] [Simple T],
      pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a) S →
      pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M) T →
      (β_ S T).hom ≫ (β_ T S).hom = 𝟙 (S ⊗ T) := by
    intro S T _ _ hS hT
    rw [pointedSubgroupProp_def, simpleSetObjProp_simple_iff] at hS hT
    rcases hS with ⟨⟨g, hg⟩, hgS⟩
    rcases hT with ⟨⟨h, hh⟩, hhT⟩
    have hsc1 : doubleBraidingScalar g h = 1 :=
      doubleBraidingScalar_eq_one_of_coprime_order hg hh (hcop.pow_left a)
    have hrep : (β_ g.1.repr h.1.repr).hom ≫ (β_ h.1.repr g.1.repr).hom =
        (1 : ℂ) • 𝟙 (g.1.repr ⊗ h.1.repr) := by
      rw [doubleBraiding_eq_smul, hsc1]
    have eS : g.1.repr ≅ S :=
      eqToIso (congrArg SimpleClasses.repr hgS) ≪≫ SimpleClasses.classOfReprIso S
    have eT : h.1.repr ≅ T :=
      eqToIso (congrArg SimpleClasses.repr hhT) ≪≫ SimpleClasses.classOfReprIso T
    simpa [one_smul] using doubleBraidingScalar_eq_of_iso eS eT hrep
  change (β_ X.obj Y.obj).hom ≫ (β_ Y.obj X.obj).hom = 𝟙 (X.obj ⊗ Y.obj)
  refine (tensorRight Y.obj).hom_ext_of_simple fun S _ s ↦ ?_
  change (s ▷ Y.obj) ≫ (β_ X.obj Y.obj).hom ≫ (β_ Y.obj X.obj).hom = (s ▷ Y.obj) ≫ 𝟙 (X.obj ⊗ Y.obj)
  by_cases hs : s = 0
  · simp [hs]
  have _ : Mono s := mono_of_ne_zero_from_simple hs
  have hSP : pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a) S :=
    (pointedSubgroupProp.{w} ℂ _).prop_of_mono s X.property
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right,
    Category.comp_id]
  suffices hSY : (β_ S Y.obj).hom ≫ (β_ Y.obj S).hom = 𝟙 (S ⊗ Y.obj) by
    rw [← Category.assoc, hSY, Category.id_comp]
  refine (tensorLeft S).hom_ext_of_simple fun T _ t ↦ ?_
  change (S ◁ t) ≫ (β_ S Y.obj).hom ≫ (β_ Y.obj S).hom = (S ◁ t) ≫ 𝟙 (S ⊗ Y.obj)
  by_cases ht : t = 0
  · simp [ht]
  have _ : Mono t := mono_of_ne_zero_from_simple ht
  have hTP : pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M) T :=
    (pointedSubgroupProp.{w} ℂ _).prop_of_mono t Y.property
  rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
    ← Category.assoc, hsimple S T hSP hTP, Category.id_comp, Category.comp_id]

private def invertibleCoprimeMulEquiv {p a M : ℕ} (hcop : Nat.Coprime p M)
    (hcard : Nat.card (InvertibleSimpleClasses.{w} ℂ C) = p ^ a * M) :
    pPrimaryInvertibleSubgroup.{w} C p a × coprimeOrderInvertibleSubgroup.{w} C M ≃*
      InvertibleSimpleClasses.{w} ℂ C := by
  let G := InvertibleSimpleClasses.{w} ℂ C
  let Gp := pPrimaryInvertibleSubgroup.{w} C p a
  let Gm := coprimeOrderInvertibleSubgroup.{w} C M
  have hcop' : Nat.Coprime (p ^ a) M := hcop.pow_left a
  let f : Gp × Gm →* G :=
    { toFun := fun xy ↦ xy.1.1 * xy.2.1
      map_one' := mul_one 1
      map_mul' := fun x y ↦ mul_mul_mul_comm _ _ _ _ }
  have hinj : Function.Injective f := by
    rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ hxy
    have hmul : x₁ * x₂⁻¹ = y₂ * y₁⁻¹ := by
      dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk] at hxy
      calc
        x₁ * x₂⁻¹ = (x₁ * y₁) * y₁⁻¹ * x₂⁻¹ := by rw [mul_inv_cancel_right]
        _ = (x₂ * y₂) * y₁⁻¹ * x₂⁻¹ := by rw [hxy]
        _ = y₂ * (y₁⁻¹ * (x₂ * x₂⁻¹)) := by
          rw [mul_comm x₂ y₂, mul_assoc, mul_assoc, mul_comm x₂ (y₁⁻¹ * x₂⁻¹), mul_assoc,
            mul_comm x₂⁻¹ x₂]
        _ = y₂ * y₁⁻¹ := by rw [mul_inv_cancel, mul_one]
    have hp1 : (x₁ * x₂⁻¹) ^ (p ^ a) = 1 := by
      rw [mul_pow, inv_pow, hx₁, hx₂, inv_one, mul_one]
    have hm1 : (x₁ * x₂⁻¹) ^ M = 1 := by
      rw [hmul, mul_pow, inv_pow, hy₂, hy₁, inv_one, mul_one]
    have h1 : x₁ * x₂⁻¹ = 1 := by
      have hd1 := orderOf_dvd_of_pow_eq_one hp1
      have hd2 := orderOf_dvd_of_pow_eq_one hm1
      exact orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    have hx : x₁ = x₂ := mul_inv_eq_one.mp h1
    have hy : y₁ = y₂ := (mul_inv_eq_one.mp (hmul.symm.trans h1)).symm
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  have hsurj : Function.Surjective f := fun g ↦ by
    have hbez : (1 : ℤ) = (p ^ a : ℤ) * Nat.gcdA (p ^ a) M + (M : ℤ) * Nat.gcdB (p ^ a) M := by
      have h := Nat.gcd_eq_gcd_ab (p ^ a) M
      rw [hcop'.gcd_eq_one, Nat.cast_one] at h
      exact h
    let x : G := g ^ ((M : ℤ) * Nat.gcdB (p ^ a) M)
    let y : G := g ^ ((p ^ a : ℤ) * Nat.gcdA (p ^ a) M)
    have hpowG : g ^ (p ^ a * M) = 1 := by
      rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hx : x ∈ Gp := by
      change x ^ (p ^ a) = 1
      dsimp only [x]
      rw [← zpow_natCast, ← zpow_mul, mul_comm ((M : ℤ) * _), ← mul_assoc,
        show ((p ^ a : ℕ) : ℤ) * (M : ℤ) = ((p ^ a * M : ℕ) : ℤ) by push_cast; rfl,
        zpow_mul, zpow_natCast, hpowG, one_zpow]
    have hy : y ∈ Gm := by
      change y ^ M = 1
      dsimp only [y]
      rw [← zpow_natCast, ← zpow_mul, mul_comm ((p ^ a : ℤ) * _), ← mul_assoc,
        show (M : ℤ) * (p ^ a : ℤ) = ((p ^ a * M : ℕ) : ℤ) by push_cast; ring,
        zpow_mul, zpow_natCast, hpowG, one_zpow]
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
    dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk, x, y]
    rw [← zpow_add, add_comm, ← hbez, zpow_one]
  exact MulEquiv.ofBijective f ⟨hinj, hsurj⟩

private lemma card_pPrimary_and_coprimeOrder {p a M : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime p M)
    (hcard : Nat.card (InvertibleSimpleClasses.{w} ℂ C) = p ^ a * M) :
    Nat.card (pPrimaryInvertibleSubgroup.{w} C p a) = p ^ a ∧
      Nat.card (coprimeOrderInvertibleSubgroup.{w} C M) = M := by
  let Gp := pPrimaryInvertibleSubgroup.{w} C p a
  let Gm := coprimeOrderInvertibleSubgroup.{w} C M
  let _ : Fintype Gp := Fintype.ofFinite _
  let _ : Fintype Gm := Fintype.ofFinite _
  have hmul : Nat.card Gp * Nat.card Gm = p ^ a * M := by
    rw [← Nat.card_prod, Nat.card_congr (invertibleCoprimeMulEquiv hcop hcard).toEquiv, hcard]
  have hcop_Gp : Nat.Coprime (Nat.card Gp) M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_Gp : q ∣ Fintype.card Gp := by
      rw [← Nat.card_eq_fintype_card]; exact hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hq_M : q ∣ M := hqdvd.trans (Nat.gcd_dvd_right _ _)
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Gp) q hq_Gp
    have hxpow : x ^ (p ^ a) = 1 := Subtype.ext
      (show (x.1 : InvertibleSimpleClasses.{w} ℂ C) ^ (p ^ a) = 1 from x.2)
    have hq_pa : q ∣ p ^ a := hx ▸ orderOf_dvd_of_pow_eq_one hxpow
    have hq_p : q = p :=
      (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq_pa)).resolve_left hq.ne_one
    subst hq_p
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_M)
  have hcop_Gm : Nat.Coprime (Nat.card Gm) (p ^ a) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_Gm : q ∣ Fintype.card Gm := by
      rw [← Nat.card_eq_fintype_card]; exact hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hq_pa : q ∣ p ^ a := hqdvd.trans (Nat.gcd_dvd_right _ _)
    have hq_p : q = p :=
      (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hq_pa)).resolve_left hq.ne_one
    subst hq_p
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card (G := Gm) q hq_Gm
    have hypow : y ^ M = 1 := Subtype.ext
      (show (y.1 : InvertibleSimpleClasses.{w} ℂ C) ^ M = 1 from y.2)
    have hq_M : q ∣ M := hy ▸ orderOf_dvd_of_pow_eq_one hypow
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_M)
  have hdvd1 : Nat.card Gp ∣ p ^ a := hcop_Gp.dvd_of_dvd_mul_right ⟨Nat.card Gm, hmul.symm⟩
  have hdvd2 : Nat.card Gm ∣ M :=
    hcop_Gm.dvd_of_dvd_mul_left ⟨Nat.card Gp, by linarith⟩
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, mul_zero] at hmul
    have hpos : 0 < Nat.card Gp * Nat.card Gm := mul_pos Nat.card_pos Nat.card_pos
    omega
  have hle1 : Nat.card Gp ≤ p ^ a := Nat.le_of_dvd (pow_pos hp.pos a) hdvd1
  have hle2 : Nat.card Gm ≤ M := Nat.le_of_dvd hMpos hdvd2
  exact ⟨le_antisymm hle1 (by nlinarith [Nat.card_pos (α := Gm)]),
    le_antisymm hle2 (by nlinarith [Nat.card_pos (α := Gp)])⟩

omit [BraidedCategory C] in
private lemma isPointedFusion_pointedSubgroupProp
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C)) :
    let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w} ℂ H)
    IsPointedFusion.{w} ℂ (pointedSubgroupProp.{w} ℂ H).FullSubcategory := by
  let _ := fullSubcategoryRigidCategory (pointedSubgroupProp.{w} ℂ H)
  dsimp only
  intro S
  rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_fullSubcategory_eq]
  let _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).mp S.2
  have hmem : simpleSetObjProp { T : SimpleClasses C | ∃ g : H, g.1.1 = T } S.repr.obj :=
    S.repr.property
  rw [simpleSetObjProp_simple_iff] at hmem
  rcases hmem with ⟨⟨g, _⟩, hg⟩
  have h1 : frobeniusPerronDim.{w} ℂ S.repr.obj = frobeniusPerronDim.{w} ℂ g.1.repr := by
    rw [← frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso S.repr.obj), hg]
  exact h1.trans g.2

end PointedBraidedPrimeSplit

section PointedBraidedPrimeSplitFintype

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]

omit [BraidedCategory C] [MonoidalLinear ℂ C] in
private lemma card_invertibleSimpleClasses_of_isPointedFusion
    (hPt : IsPointedFusion.{w} ℂ C) :
    (Nat.card (InvertibleSimpleClasses.{w} ℂ C) : ℝ) = frobeniusPerronGlobalDim.{w} ℂ C := by
  rw [frobeniusPerronGlobalDim_def]
  have h1 : ∀ S : SimpleClasses C, frobeniusPerronDim.{w} ℂ S.repr ^ 2 = 1 := fun S ↦ by
    rw [hPt S, one_pow]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have heq : InvertibleSimpleClasses.{w} ℂ C ≃ SimpleClasses C :=
    { toFun := Subtype.val
      invFun := fun S ↦ ⟨S, hPt S⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]

/-- In any pointed braided complex fusion category of global dimension `p ^ a * M` with
`Nat.Coprime p M`, the Deligne tensor product functor from the `p`-primary and coprime-order
pointed fusion subcategories is an equivalence of categories. -/
theorem isEquivalence_deligneTensorFunctor_pointedSplit
    {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C) (hcop : Nat.Coprime p M)
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    (deligneTensorFunctor (k := ℂ)
      (pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a)).ι
      (pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M)).ι).IsEquivalence := by
  classical
  let Gp := pPrimaryInvertibleSubgroup.{w} C p a
  let Gm := coprimeOrderInvertibleSubgroup.{w} C M
  let Pp := pointedSubgroupProp.{w} ℂ Gp
  let Pm := pointedSubgroupProp.{w} ℂ Gm
  let _ := fullSubcategoryRigidCategory Pp
  let _ := fullSubcategoryRigidCategory Pm
  let F := deligneTensorFunctor (k := ℂ) Pp.ι Pm.ι
  have hcard : Nat.card (InvertibleSimpleClasses.{w} ℂ C) = p ^ a * M := by
    have hR : (Nat.card (InvertibleSimpleClasses.{w} ℂ C) : ℝ) = ((p ^ a * M : ℕ) : ℝ) :=
      (card_invertibleSimpleClasses_of_isPointedFusion hPt).trans hFP
    exact_mod_cast hR
  let eG := invertibleCoprimeMulEquiv (C := C) hcop hcard
  have hclass_obj : ∀ (S : SimpleClasses Pp.FullSubcategory),
      ∃ g : Gp, g.1.1 = (simpleClassesFullSubcategoryEquiv Pp S).1 := fun S ↦ by
    have hmem : pointedSubgroupProp.{w} ℂ Gp (simpleClassesFullSubcategoryEquiv Pp S).1.repr :=
      (simpleClassesFullSubcategoryEquiv Pp S).2
    rw [pointedSubgroupProp_def, simpleSetObjProp_repr_iff] at hmem
    exact hmem
  have hclass_obj_m : ∀ (T : SimpleClasses Pm.FullSubcategory),
      ∃ h : Gm, h.1.1 = (simpleClassesFullSubcategoryEquiv Pm T).1 := fun T ↦ by
    have hmem : pointedSubgroupProp.{w} ℂ Gm (simpleClassesFullSubcategoryEquiv Pm T).1.repr :=
      (simpleClassesFullSubcategoryEquiv Pm T).2
    rw [pointedSubgroupProp_def, simpleSetObjProp_repr_iff] at hmem
    exact hmem
  have hbox_iso (S : SimpleClasses Pp.FullSubcategory) (T : SimpleClasses Pm.FullSubcategory) :
      let g := (hclass_obj S).choose
      let h := (hclass_obj_m T).choose
      Nonempty (F.obj (deligneBox ℂ S.repr T.repr) ≅ (eG (g, h)).1.repr) := by
    let g := (hclass_obj S).choose
    let h := (hclass_obj_m T).choose
    have hg : g.1.1 = (simpleClassesFullSubcategoryEquiv Pp S).1 := (hclass_obj S).choose_spec
    have hh : h.1.1 = (simpleClassesFullSubcategoryEquiv Pm T).1 := (hclass_obj_m T).choose_spec
    have eS : S.repr.obj ≅ g.1.1.repr :=
      (simpleClassesFullSubcategoryEquivReprIso Pp S).symm ≪≫
        eqToIso (congrArg SimpleClasses.repr hg.symm)
    have eT : T.repr.obj ≅ h.1.1.repr :=
      (simpleClassesFullSubcategoryEquivReprIso Pm T).symm ≪≫
        eqToIso (congrArg SimpleClasses.repr hh.symm)
    exact ⟨deligneTensorFunctorObjBoxIso (k := ℂ) Pp.ι Pm.ι S.repr T.repr ≪≫
      tensorIso eS eT ≪≫ (invertibleSimpleClassesMulReprIso ℂ g.1 h.1).symm⟩
  have hfinrank_box (S₁ S₂ : SimpleClasses Pp.FullSubcategory)
      (T₁ T₂ : SimpleClasses Pm.FullSubcategory) :
      Module.finrank ℂ (F.obj (deligneBox ℂ S₁.repr T₁.repr) ⟶
          F.obj (deligneBox ℂ S₂.repr T₂.repr)) =
        if S₁ = S₂ ∧ T₁ = T₂ then 1 else 0 := by
    let g₁ := (hclass_obj S₁).choose; let h₁ := (hclass_obj_m T₁).choose
    let g₂ := (hclass_obj S₂).choose; let h₂ := (hclass_obj_m T₂).choose
    obtain ⟨i₁⟩ := hbox_iso S₁ T₁
    obtain ⟨i₂⟩ := hbox_iso S₂ T₂
    rw [(Linear.homCongr ℂ i₁ i₂).finrank_eq, finrank_hom_simple_simple]
    have hSiff : g₁ = g₂ ↔ S₁ = S₂ := by
      constructor
      · intro hg
        apply (simpleClassesFullSubcategoryEquiv Pp).injective
        apply Subtype.ext
        rw [← (hclass_obj S₁).choose_spec, ← (hclass_obj S₂).choose_spec]
        exact congrArg (fun x : Gp ↦ x.1.1) hg
      · rintro rfl; rfl
    have hTiff : h₁ = h₂ ↔ T₁ = T₂ := by
      constructor
      · intro hh
        apply (simpleClassesFullSubcategoryEquiv Pm).injective
        apply Subtype.ext
        rw [← (hclass_obj_m T₁).choose_spec, ← (hclass_obj_m T₂).choose_spec]
        exact congrArg (fun y : Gm ↦ y.1.1) hh
      · rintro rfl; rfl
    have hiff : Nonempty ((eG (g₁, h₁)).1.repr ≅ (eG (g₂, h₂)).1.repr) ↔ S₁ = S₂ ∧ T₁ = T₂ := by
      rw [← SimpleClasses.eq_iff_nonempty_iso, ← Subtype.ext_iff, eG.injective.eq_iff,
        Prod.mk.injEq]
      exact and_congr hSiff hTiff
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  have hinj_box (S₁ S₂ : SimpleClasses Pp.FullSubcategory)
      (T₁ T₂ : SimpleClasses Pm.FullSubcategory) :
      Function.Injective (F.map (X := deligneBox ℂ S₁.repr T₁.repr)
        (Y := deligneBox ℂ S₂.repr T₂.repr)) := by
    let U₁ := deligneBox ℂ S₁.repr T₁.repr; let U₂ := deligneBox ℂ S₂.repr T₂.repr
    change Function.Injective (F.mapLinearMap ℂ (X := U₁) (Y := U₂))
    by_cases h : S₁ = S₂ ∧ T₁ = T₂
    · rcases h with ⟨rfl, rfl⟩
      have hdom : Module.finrank ℂ (U₁ ⟶ U₁) = 1 := by rw [finrank_hom_simpleBox]; simp
      have hcod : Module.finrank ℂ (F.obj U₁ ⟶ F.obj U₁) = 1 := by rw [hfinrank_box]; simp
      rw [← LinearMap.ker_eq_bot]
      by_contra hbot
      have htop : LinearMap.ker (F.mapLinearMap ℂ (X := U₁) (Y := U₁)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
          rw [hdom]; exact Nat.pos_of_ne_zero fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
      have hid0 : F.map (𝟙 U₁) = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
      rw [CategoryTheory.Functor.map_id] at hid0
      have _ : Subsingleton (F.obj U₁ ⟶ F.obj U₁) :=
        ⟨fun f g ↦ by rw [← Category.id_comp f, ← Category.id_comp g, hid0, zero_comp, zero_comp]⟩
      have h0 : Module.finrank ℂ (F.obj U₁ ⟶ F.obj U₁) = 0 := Module.finrank_zero_of_subsingleton
      omega
    · have hdom : Module.finrank ℂ (U₁ ⟶ U₂) = 0 := by
        rw [finrank_hom_simpleBox]; split_ifs with h12; exacts [False.elim (h h12), rfl]
      have _ : Subsingleton (U₁ ⟶ U₂) := (Module.finrank_zero_iff (R := ℂ)).mp hdom
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  have hfinrank_eq (M N : DeligneProd ℂ Pp.FullSubcategory Pm.FullSubcategory) :
      Module.finrank ℂ (F.obj M ⟶ F.obj N) = Module.finrank ℂ (M ⟶ N) := by
    obtain ⟨ι, hι, p', ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox ℂ M
    obtain ⟨κ, hκ, q', ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox ℂ N
    let _ := hι; let _ := hκ
    let fM := fun a ↦ deligneBox ℂ (p' a).1.repr (p' a).2.repr
    let fN := fun b ↦ deligneBox ℂ (q' b).1.repr (q' b).2.repr
    rw [(Linear.homCongr ℂ (F.mapIso eM ≪≫ F.mapBiproduct fM)
        (F.mapIso eN ≪≫ F.mapBiproduct fN)).finrank_eq, TauCeti.finrank_hom_biproduct,
      (Linear.homCongr ℂ eM eN).finrank_eq, TauCeti.finrank_hom_biproduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TauCeti.finrank_homTo_biproduct, TauCeti.finrank_homTo_biproduct]
    exact Finset.sum_congr rfl fun b _ ↦ by
      change Module.finrank ℂ (F.obj (fM a) ⟶ F.obj (fN b)) = Module.finrank ℂ (fM a ⟶ fN b)
      rw [hfinrank_box, finrank_hom_simpleBox]
  have hFaith : F.Faithful :=
    { map_injective := fun {M N} g₁ g₂ hg ↦ by
        obtain ⟨ι, hι, p', ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox ℂ M
        obtain ⟨κ, hκ, q', ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox ℂ N
        let _ := hι; let _ := hκ
        rw [← cancel_epi eM.inv, ← cancel_mono eN.hom]
        refine biproduct.hom_ext' _ _ fun a ↦ biproduct.hom_ext _ _ fun b ↦ ?_
        apply hinj_box (p' a).1 (q' b).1 (p' a).2 (q' b).2
        simp only [Functor.map_comp, hg] }
  have hFull : F.Full :=
    { map_surjective := fun {M N} ↦
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := F.mapLinearMap ℂ (X := M) (Y := N)) (hfinrank_eq M N).symm).mp
          hFaith.map_injective }
  have hEss : F.EssSurj :=
    { mem_essImage := fun X ↦ by
        obtain ⟨ι, hι, g, hg, _, ⟨eX⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
        let _ := hι; let _ := hg
        have hex (i : ι)
          : ∃ p' : SimpleClasses Pp.FullSubcategory × SimpleClasses Pm.FullSubcategory,
            Nonempty (F.obj (deligneBox ℂ p'.1.repr p'.2.repr) ≅ g i) := by
          let cls : InvertibleSimpleClasses.{w} ℂ C :=
            ⟨SimpleClasses.classOf (g i), hPt (SimpleClasses.classOf (g i))⟩
          obtain ⟨⟨x, y⟩, hxy⟩ := eG.surjective cls
          let S : SimpleClasses Pp.FullSubcategory :=
            (simpleClassesFullSubcategoryEquiv Pp).symm
              ⟨x.1.1, (simpleSetObjProp_repr_iff _ _).mpr ⟨x, rfl⟩⟩
          let T : SimpleClasses Pm.FullSubcategory :=
            (simpleClassesFullSubcategoryEquiv Pm).symm
              ⟨y.1.1, (simpleSetObjProp_repr_iff _ _).mpr ⟨y, rfl⟩⟩
          have hxS : (hclass_obj S).choose = x := by
            have h1 : (hclass_obj S).choose.1.1 = x.1.1 := by
              have hspec := (hclass_obj S).choose_spec
              have heq : (simpleClassesFullSubcategoryEquiv Pp S).1 = x.1.1 :=
                congrArg Subtype.val ((simpleClassesFullSubcategoryEquiv Pp).apply_symm_apply _)
              exact hspec.trans heq
            exact Subtype.ext (Subtype.ext h1)
          have hyT : (hclass_obj_m T).choose = y := by
            have h1 : (hclass_obj_m T).choose.1.1 = y.1.1 := by
              have hspec := (hclass_obj_m T).choose_spec
              have heq : (simpleClassesFullSubcategoryEquiv Pm T).1 = y.1.1 :=
                congrArg Subtype.val ((simpleClassesFullSubcategoryEquiv Pm).apply_symm_apply _)
              exact hspec.trans heq
            exact Subtype.ext (Subtype.ext h1)
          obtain ⟨iBox⟩ := hbox_iso S T
          rw [hxS, hyT, hxy] at iBox
          exact ⟨(S, T), ⟨iBox ≪≫ SimpleClasses.classOfReprIso (g i)⟩⟩
        choose p' hp' using hex
        let fM : ι → DeligneProd ℂ Pp.FullSubcategory Pm.FullSubcategory :=
          fun i ↦ deligneBox ℂ (p' i).1.repr (p' i).2.repr
        exact ⟨⨁ fM, ⟨F.mapBiproduct fM ≪≫ biproduct.mapIso (fun i ↦ (hp' i).some) ≪≫ eX.symm⟩⟩ }
  exact { faithful := hFaith, full := hFull, essSurj := hEss }

/-- Explicit braided `ℂ`-linear strong monoidal equivalence for the prime-primary splitting of
any pointed braided complex fusion category (no modularity or ambient pivotal hypothesis). -/
def pointedBraidedPrimeSplitEquiv {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C)
    (hcop : Nat.Coprime p M) (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    DeligneProd ℂ
      (pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a)).FullSubcategory
      (pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M)).FullSubcategory ≌ C :=
  let _ := isEquivalence_deligneTensorFunctor_pointedSplit hPt hcop hFP
  (deligneTensorFunctor (k := ℂ)
    (pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a)).ι
    (pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M)).ι).asEquivalence

/-- The forward functor of `pointedBraidedPrimeSplitEquiv` is `deligneTensorFunctor`. -/
@[simp]
theorem pointedBraidedPrimeSplitEquiv_functor {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C)
    (hcop : Nat.Coprime p M) (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    (pointedBraidedPrimeSplitEquiv hPt hcop hFP).functor =
      deligneTensorFunctor (k := ℂ)
        (pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a)).ι
        (pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M)).ι := by rfl

/-- Additivity of `(pointedBraidedPrimeSplitEquiv hPt hcop hFP).functor`. -/
instance instAdditive_pointedBraidedPrimeSplitEquiv {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C)
    (hcop : Nat.Coprime p M) (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    (pointedBraidedPrimeSplitEquiv hPt hcop hFP).functor.Additive := by
  rw [pointedBraidedPrimeSplitEquiv_functor]; infer_instance

/-- `ℂ`-linearity of `(pointedBraidedPrimeSplitEquiv hPt hcop hFP).functor`. -/
instance instLinear_pointedBraidedPrimeSplitEquiv {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C)
    (hcop : Nat.Coprime p M) (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    Functor.Linear ℂ (pointedBraidedPrimeSplitEquiv hPt hcop hFP).functor := by
  rw [pointedBraidedPrimeSplitEquiv_functor]; infer_instance

/-- Braided strong monoidal structure on `(pointedBraidedPrimeSplitEquiv hPt hcop hFP).functor`. -/
instance instBraidedPointedBraidedPrimeSplitEquiv {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C)
    (hcop : Nat.Coprime p M) (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    (pointedBraidedPrimeSplitEquiv hPt hcop hFP).functor.Braided := by
  rw [pointedBraidedPrimeSplitEquiv_functor]
  exact deligneTensorFunctorBraided (k := ℂ)
    (pointedSubgroupProp.{w} ℂ (pPrimaryInvertibleSubgroup.{w} C p a)).ι
    (pointedSubgroupProp.{w} ℂ (coprimeOrderInvertibleSubgroup.{w} C M)).ι
    (pointedBraided_pPrimary_centralizes_coprime hcop)

/-- **Unconditional DGNO Theorem 1.1 for all pointed braided complex fusion categories**:
without modularity or ambient pivotal hypotheses, any pointed braided complex fusion category of
global dimension `p ^ a * M` (`Nat.Prime p`, `Nat.Coprime p M`) decomposes via
`deligneTensorFunctor` as a braided `ℂ`-linear strong monoidal Deligne product of a `p`-fusion
pointed subcategory of dimension `p ^ a` and a pointed (hence nilpotent) subcategory of dimension
`M` that Müger-centralize each other. -/
theorem pointedBraided_prime_split {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C)
    (hp : Nat.Prime p) (hcop : Nat.Coprime p M)
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    let Gp := pPrimaryInvertibleSubgroup.{w} C p a
    let Gm := coprimeOrderInvertibleSubgroup.{w} C M
    let Pp := pointedSubgroupProp.{w} ℂ Gp
    let Pm := pointedSubgroupProp.{w} ℂ Gm
    let _ := fullSubcategoryRigidCategory Pp
    let _ := fullSubcategoryRigidCategory Pm
    (∀ (X : Pp.FullSubcategory) (Y : Pm.FullSubcategory), BraidedCentralizes X.obj Y.obj) ∧
      (deligneTensorFunctor (k := ℂ) Pp.ι Pm.ι).IsEquivalence ∧
      IsPFusion.{w} ℂ Pp.FullSubcategory p ∧
      IsPointedFusion.{w} ℂ Pm.FullSubcategory ∧
      IsNilpotentFusion Pm.FullSubcategory ∧
      frobeniusPerronGlobalDim.{w} ℂ Pp.FullSubcategory = ((p ^ a : ℕ) : ℝ) ∧
      frobeniusPerronGlobalDim.{w} ℂ Pm.FullSubcategory = (M : ℝ) := by
  let Gp := pPrimaryInvertibleSubgroup.{w} C p a
  let Gm := coprimeOrderInvertibleSubgroup.{w} C M
  let Pp := pointedSubgroupProp.{w} ℂ Gp
  let Pm := pointedSubgroupProp.{w} ℂ Gm
  let _ := fullSubcategoryRigidCategory Pp
  let _ := fullSubcategoryRigidCategory Pm
  have hcard : Nat.card (InvertibleSimpleClasses.{w} ℂ C) = p ^ a * M := by
    have hR : (Nat.card (InvertibleSimpleClasses.{w} ℂ C) : ℝ) = ((p ^ a * M : ℕ) : ℝ) :=
      (card_invertibleSimpleClasses_of_isPointedFusion hPt).trans hFP
    exact_mod_cast hR
  obtain ⟨hcard_p, hcard_m⟩ := card_pPrimary_and_coprimeOrder (C := C) hp hcop hcard
  have hFP_p : frobeniusPerronGlobalDim.{w} ℂ Pp.FullSubcategory = ((p ^ a : ℕ) : ℝ) := by
    rw [frobeniusPerronGlobalDim_pointedSubgroupProp ℂ Gp, hcard_p]
  have hFP_m : frobeniusPerronGlobalDim.{w} ℂ Pm.FullSubcategory = (M : ℝ) := by
    rw [frobeniusPerronGlobalDim_pointedSubgroupProp ℂ Gm, hcard_m]
  have hPt_m : IsPointedFusion.{w} ℂ Pm.FullSubcategory :=
    isPointedFusion_pointedSubgroupProp Gm
  exact ⟨pointedBraided_pPrimary_centralizes_coprime hcop,
    isEquivalence_deligneTensorFunctor_pointedSplit hPt hcop hFP,
    ⟨hp, ⟨a, hFP_p⟩⟩,
    hPt_m,
    isNilpotentFusion_of_isPointedFusion hPt_m,
    hFP_p,
    hFP_m⟩

end PointedBraidedPrimeSplitFintype

/-! ### 3. DGNO Modular Nilpotent Prime-Primary Splitting via Müger Factorization -/

section ModularNilpotentSplit

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [SphericalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Fintype (SimpleClasses C)] [IsPseudoUnitary.{w} C] [IsModularCategory ℂ C]

/-- **DGNO modular nilpotent prime-primary splitting from a modular `p`-fusion subcategory**:
in a pseudo-unitary modular nilpotent fusion category `C` of dimension `p ^ a * M` (`Nat.Prime p`),
any modular fusion subcategory `P` of dimension `p ^ a` splits `C` via `mugerFactorizationEquiv` as
a braided pivotal `ℂ`-linear equivalence
`DeligneProd ℂ P.FullSubcategory (mugerCentralizerProp P).FullSubcategory ≌ C`, with
`P.FullSubcategory` a `p`-fusion category of dimension `p ^ a` and `(mugerCentralizerProp P)` a
modular nilpotent fusion category of dimension `M`. -/
theorem modularNilpotent_prime_split_of_modular_pSubcat (P : ObjectProperty C)
    [IsFusionSubcategory P] (hNil : IsNilpotentFusion C) {p a M : ℕ} (hp : Nat.Prime p)
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ))
    (hModP : let _ := fullSubcategoryRigidCategory P; let _ := fullSubcategoryPivotalCategory P
      IsModularCategory ℂ P.FullSubcategory)
    (hFP_P : let _ := fullSubcategoryRigidCategory P
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory = ((p ^ a : ℕ) : ℝ)) :
    let _ := fullSubcategoryRigidCategory P
    let _ := fullSubcategoryPivotalCategory P
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
    Nonempty (mugerFactorizationEquiv P hModP).functor.Braided ∧
      (mugerFactorizationEquiv P hModP).functor.IsPivotal ∧
      IsPFusion.{w} ℂ P.FullSubcategory p ∧
      IsNilpotentFusion (mugerCentralizerProp P).FullSubcategory ∧
      IsModularCategory ℂ (mugerCentralizerProp P).FullSubcategory ∧
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory = ((p ^ a : ℕ) : ℝ) ∧
      frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory = (M : ℝ) := by
  let _ := fullSubcategoryRigidCategory P
  let _ := fullSubcategoryPivotalCategory P
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
  let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
  have hFP_P' :
      frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory = (M : ℝ) := by
    have hprod := frobeniusPerronGlobalDim_mul_mugerCentralizer_eq.{w} P
    dsimp only at hprod hFP_P
    rw [hFP_P, hFP, Nat.cast_mul] at hprod
    have hpos : (((p ^ a : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos a).ne'
    exact mul_left_cancel₀ hpos hprod
  exact ⟨⟨instBraidedMugerFactorizationEquiv P hModP⟩,
    instIsPivotal_mugerFactorizationEquiv P hModP,
    ⟨hp, ⟨a, hFP_P⟩⟩,
    isNilpotentFusion_fullSubcategory (mugerCentralizerProp P) hNil,
    isModularCategory_mugerCentralizer P hModP,
    hFP_P,
    hFP_P'⟩

/-- **DGNO modular nilpotent prime-primary splitting from a coprime pointed subgroup**:
in a pseudo-unitary modular nilpotent fusion category `C` of dimension `p ^ a * M` (`Nat.Prime p`,
`Nat.Coprime p M`), any subgroup `H ≤ InvertibleSimpleClasses ℂ C` of order `p ^ a` yields a
braided pivotal `ℂ`-linear equivalence
`DeligneProd ℂ (pointedSubgroupProp ℂ H).FullSubcategory (mugerCentralizerProp _).FullSubcategory`
`≌ C` via `pointedMugerFactorizationEquivOfCoprime`, with `IsPFusion`, `IsNilpotentFusion`,
`IsModularCategory`, and dimensions `p ^ a` and `M`. -/
theorem modularNilpotent_prime_split_of_coprime_pointed
    (H : Subgroup (InvertibleSimpleClasses.{w} ℂ C)) (hNil : IsNilpotentFusion C)
    {p a M : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p M)
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ))
    (hH : Nat.card H = p ^ a) :
    let P := pointedSubgroupProp.{w} ℂ H
    let _ := fullSubcategoryRigidCategory P
    let _ := fullSubcategoryPivotalCategory P
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
    have hFP' : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ) := by
      rw [hH]; exact hFP
    have hcop' : Nat.Coprime (Nat.card H) M := hH ▸ hcop.pow_left a
    Nonempty (pointedMugerFactorizationEquivOfCoprime H hFP' hcop').functor.Braided ∧
      (pointedMugerFactorizationEquivOfCoprime H hFP' hcop').functor.IsPivotal ∧
      IsPFusion.{w} ℂ P.FullSubcategory p ∧
      IsNilpotentFusion (mugerCentralizerProp P).FullSubcategory ∧
      IsModularCategory ℂ (mugerCentralizerProp P).FullSubcategory ∧
      frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory = ((p ^ a : ℕ) : ℝ) ∧
      frobeniusPerronGlobalDim.{w} ℂ (mugerCentralizerProp P).FullSubcategory = (M : ℝ) := by
  let P := pointedSubgroupProp.{w} ℂ H
  let _ := fullSubcategoryRigidCategory P
  let _ := fullSubcategoryPivotalCategory P
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
  let _ := fullSubcategoryPivotalCategory (mugerCentralizerProp P)
  have hFP' : frobeniusPerronGlobalDim.{w} ℂ C = ((Nat.card H * M : ℕ) : ℝ) := by
    rw [hH]; exact hFP
  have hcop' : Nat.Coprime (Nat.card H) M := hH ▸ hcop.pow_left a
  have hFP_P : frobeniusPerronGlobalDim.{w} ℂ P.FullSubcategory = ((p ^ a : ℕ) : ℝ) := by
    rw [frobeniusPerronGlobalDim_pointedSubgroupProp ℂ H, hH]
  exact ⟨⟨instBraidedPointedMugerFactorizationEquivOfCoprime H hFP' hcop'⟩,
    instIsPivotal_pointedMugerFactorizationEquivOfCoprime H hFP' hcop',
    ⟨hp, ⟨a, hFP_P⟩⟩,
    isNilpotentFusion_fullSubcategory (mugerCentralizerProp P) hNil,
    isModularCategory_mugerCentralizer_pointedSubgroupProp_of_coprime H hFP' hcop',
    hFP_P,
    frobeniusPerronGlobalDim_mugerCentralizer_pointedSubgroupProp_of_coprime H hFP'⟩

end ModularNilpotentSplit

/-! ### 4. Non-Degenerate Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive non-vacuity witness**: the pointed braided complex fusion category
`PointedGradedVec ℂ (Multiplicative (ZMod 6))` with trivial abelian 3-cocycle admits a unique
positive spherical pivotal structure (without ambient pivotal input) and splits unconditionally
into a `2`-fusion subcategory of dimension `2` and a pointed nilpotent subcategory of dimension
`3` via `pointedBraided_prime_split`. -/
private theorem pointedBraided_prime_split_zmod6_witness :
    let G := Multiplicative (ZMod 6)
    let C := PointedGradedVec ℂ G (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle
    let G₂ := pPrimaryInvertibleSubgroup.{0} C 2 1
    let G₃ := coprimeOrderInvertibleSubgroup.{0} C 3
    let P₂ := pointedSubgroupProp.{0} ℂ G₂
    let P₃ := pointedSubgroupProp.{0} ℂ G₃
    let _ := fullSubcategoryRigidCategory P₂
    let _ := fullSubcategoryRigidCategory P₃
    (∃! P : PivotalCategory C,
        (∀ X : C, @leftDim C _ _ _ P X = (frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
          (let _ := P; SphericalCategory C)) ∧
      (∀ (X : P₂.FullSubcategory) (Y : P₃.FullSubcategory), BraidedCentralizes X.obj Y.obj) ∧
      (deligneTensorFunctor (k := ℂ) P₂.ι P₃.ι).IsEquivalence ∧
      IsPFusion.{0} ℂ P₂.FullSubcategory 2 ∧
      IsPointedFusion.{0} ℂ P₃.FullSubcategory ∧
      IsNilpotentFusion P₃.FullSubcategory ∧
      frobeniusPerronGlobalDim.{0} ℂ P₂.FullSubcategory = 2 ∧
      frobeniusPerronGlobalDim.{0} ℂ P₃.FullSubcategory = 3 := by
  let G := Multiplicative (ZMod 6)
  let C := PointedGradedVec ℂ G (AbelianThreeCocycle.trivial G ℂ).toNormalizedThreeCocycle
  have hPt : IsPointedFusion.{0} ℂ C := PointedGradedVec.isPointedFusion
  have hFP : frobeniusPerronGlobalDim.{0} ℂ C = ((2 ^ 1 * 3 : ℕ) : ℝ) := by
    rw [PointedGradedVec.frobeniusPerronGlobalDim_eq_card]
    have hcard : Nat.card G = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [hcard]; norm_num
  have hsplit := pointedBraided_prime_split (C := C) (p := 2) (a := 1) (M := 3)
    hPt Nat.prime_two (by decide) hFP
  refine ⟨existsUnique_positive_spherical_pivotalCategory_of_pointed_braided hPt, ?_⟩
  simpa using hsplit

/-- **Sharpness witness (`Nat.Coprime p M` cannot be dropped)**: the cyclic group
`Multiplicative (ZMod 4)` of order `4 = 2 ^ 1 * 2` admits no direct-product decomposition
`H₁ × H₂ ≃* Multiplicative (ZMod 4)` with `Nat.card H₁ = 2` and `Nat.card H₂ = 2`. -/
private theorem not_coprime_split_zmod4_sharpness :
    ¬ ∃ (H₁ H₂ : Subgroup (Multiplicative (ZMod 4))),
        Nat.card H₁ = 2 ∧ Nat.card H₂ = 2 ∧ Nonempty (H₁ × H₂ ≃* Multiplicative (ZMod 4)) := by
  rintro ⟨H₁, H₂, h₁, h₂, ⟨e⟩⟩
  let _ : Fintype H₁ := Fintype.ofFinite _
  let _ : Fintype H₂ := Fintype.ofFinite _
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  have hsq : g ^ 2 = 1 := by
    obtain ⟨⟨x, y⟩, hxy⟩ := e.surjective g
    have hx : x ^ 2 = 1 := by
      rw [← h₁, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hy : y ^ 2 = 1 := by
      rw [← h₂, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hpair : (x, y) ^ 2 = 1 := Prod.ext hx hy
    rw [← hxy, ← map_pow, hpair, map_one]
  have hne : g ^ 2 ≠ 1 := by decide
  exact hne hsq

end Witnesses

end PaperLib.CategoryTheory
