/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.FusionCategory.CenterDivisibility
public import PaperLib.CategoryTheory.FusionCategory.ModularFactorization
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

import Mathlib.GroupTheory.PGroup
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Semisimple.Monoidal

/-!
# Transparent Invertibles, Fermion Freeness, and Prime-Order Bosons

Develops the theory of invertible simple objects, transparency, fermion freeness via ribbon
twists, and existence of prime-order transparent bosons in weakly integral complex braided fusion
categories equipped with their canonical positive spherical pivotal structure.

## Main declarations

* `PaperLib.CategoryTheory.prime_dvd_card_invertible_of_fpDim_prime_pow`,
  `PaperLib.CategoryTheory.braiding_comp_braiding_eq_id_of_coprime_order_grading`,
  `PaperLib.CategoryTheory.not_nonempty_iso_tensor_of_fermion`,
  `PaperLib.CategoryTheory.exists_bosonic_transparent_prime_order`.

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.ExactPairing TauCeti

universe w' v u

namespace PaperLib.CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ### 1. Prime-Power Invertibles, Transparency, Fermions, and Bosons -/

section InvertiblesAndBosons

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  [RigidCategory C] [PivotalCategory C] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
/-- An object whose endomorphism space is `1`-dimensional over `ℂ` is simple. -/
theorem simple_of_finrank_end_eq_one {X : C} (h1 : Module.finrank ℂ (X ⟶ X) = 1) :
    Simple X := by
  classical
  obtain ⟨ι, hι, f, hf, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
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

omit [BraidedCategory C] [PivotalCategory C] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
private lemma simple_tensorObj_of_unit_iso_left {G X : C} [Simple X]
    (e : Gᘁ ⊗ G ≅ 𝟙_ C) : Simple (G ⊗ X) := by
  apply simple_of_finrank_end_eq_one
  let e1 : (G ⊗ X ⟶ G ⊗ X) ≃ₗ[ℂ] (Gᘁ ⊗ (G ⊗ X) ⟶ X) :=
    (TauCeti.tensorLeftHomLinearEquiv ℂ (G ⊗ X) G Gᘁ X).symm
  let e2 : Gᘁ ⊗ (G ⊗ X) ≅ X := (α_ Gᘁ G X).symm ≪≫ tensorIso e (Iso.refl X) ≪≫ λ_ X
  rw [e1.finrank_eq, (Linear.homCongr ℂ e2 (Iso.refl X)).finrank_eq, finrank_hom_simple_simple]
  simp

omit [PivotalCategory C] [Fintype (SimpleClasses C)] in
private lemma simple_tensorObj_of_invertible_left
    [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{w'} ℂ C) (X : C) [Simple X] :
    Simple (g.1.repr ⊗ X) := by
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  obtain ⟨e⟩ := (isInvertibleSimpleClass_iff_nonempty_iso_unit ℂ g.1).mp g.2
  exact simple_tensorObj_of_unit_iso_left (β_ g.1.reprᘁ g.1.repr ≪≫ e)

/-- If `C` is a complex braided fusion category with canonical positive pivotal structure and
`FPdim(C) = q ^ b` (`q` prime, `b ≥ 1`), then `q ∣ |G(C)|`. -/
theorem prime_dvd_card_invertible_of_fpDim_prime_pow
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    {q b : ℕ} (hq : Nat.Prime q) (hb : 1 ≤ b)
    (hdim : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C = ((q ^ b : ℕ) : ℝ)) :
    q ∣ Nat.card (InvertibleSimpleClasses.{w'} ℂ C) := by
  classical
  have hWI : IsWeaklyIntegral.{w'} ℂ C := ⟨q ^ b, hdim⟩
  have hsq (S : SimpleClasses C) :
      ∃ m : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 = (m : ℝ) :=
    (exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral hWI S).imp fun _ h ↦ h.2
  choose m hm using hsq
  have hsum_nat : ∑ S : SimpleClasses C, m S = q ^ b := by
    have hR : ((∑ S : SimpleClasses C, m S : ℕ) : ℝ) = ((q ^ b : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← hdim, TauCeti.frobeniusPerronGlobalDim_def]
      exact Finset.sum_congr rfl fun S _ ↦ (hm S).symm
    exact_mod_cast hR
  let invF := Finset.univ.filter (fun S : SimpleClasses C ↦ IsInvertibleSimpleClass.{w'} ℂ S)
  let nonF := Finset.univ.filter (fun S : SimpleClasses C ↦ ¬ IsInvertibleSimpleClass.{w'} ℂ S)
  have hsplit : ∑ S ∈ invF, m S + ∑ S ∈ nonF, m S = q ^ b := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_nat]
  have hinv_sum : ∑ S ∈ invF, m S = Nat.card (InvertibleSimpleClasses.{w'} ℂ C) := by
    have h1 : ∀ S ∈ invF, m S = 1 := fun S hS ↦ by
      have hS' : TauCeti.frobeniusPerronDim.{w'} ℂ S.repr = 1 := (Finset.mem_filter.mp hS).2
      have hR : (m S : ℝ) = (1 : ℕ) := by rw [← hm S, hS']; norm_num
      exact_mod_cast hR
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnon_dvd : q ∣ ∑ S ∈ nonF, m S := by
    refine Finset.dvd_sum fun S hS ↦ ?_
    have hnot : ¬ IsInvertibleSimpleClass.{w'} ℂ S := (Finset.mem_filter.mp hS).2
    have hgt1 : 1 < m S := by
      have hge : 1 ≤ TauCeti.frobeniusPerronDim.{w'} ℂ S.repr :=
        TauCeti.one_le_frobeniusPerronDim ℂ (Simple.not_isZero S.repr)
      have hne : TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ≠ 1 := hnot
      have hgtR : (1 : ℝ) < (m S : ℝ) := by
        rw [← hm S]
        have hlt : (1 : ℝ) < TauCeti.frobeniusPerronDim.{w'} ℂ S.repr := lt_of_le_of_ne hge hne.symm
        nlinarith
      exact_mod_cast hgtR
    have hdvd : m S ∣ (q ^ b) ^ 2 := sq_frobeniusPerronDim_dvd_sq hpos hdim S (hm S)
    rw [← pow_mul] at hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    have hk_pos : 0 < k := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, pow_zero] at hk; omega
    rw [hk]
    exact dvd_pow_self q hk_pos.ne'
  have hqb_dvd : q ∣ q ^ b := dvd_pow_self q (by omega)
  rw [hinv_sum] at hsplit
  exact (Nat.dvd_add_left hnon_dvd).mp (hsplit.symm ▸ hqb_dvd)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
/-- If `X ⊗ Y` is simple, the double braiding on `X ⊗ Y` is a nonzero scalar multiple of the
identity. -/
theorem doubleBraiding_eq_smul_of_simple_tensor
    {X Y : C} [Simple (X ⊗ Y)] :
    ∃ c : ℂˣ, (β_ X Y).hom ≫ (β_ Y X).hom = (c : ℂ) • 𝟙 (X ⊗ Y) := by
  let f : X ⊗ Y ⟶ X ⊗ Y := (β_ X Y).hom ≫ (β_ Y X).hom
  let c : ℂ := endAlgEquivOfSimple ℂ (X ⊗ Y) (End.of f)
  have hf : f = c • 𝟙 (X ⊗ Y) := (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of f)).symm
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hf
    have h1 : 𝟙 (X ⊗ Y) = 0 := by
      calc 𝟙 (X ⊗ Y) = f ≫ (β_ Y X).inv ≫ (β_ X Y).inv := by simp [f]
        _ = 0 := by rw [hf, zero_comp]
    exact CategoryTheory.id_ne_zero (X ⊗ Y) h1
  exact ⟨Units.mk0 c hc_ne, hf⟩

omit [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
/-- Multiplicativity of scalar double braidings in the right tensor factor. -/
theorem doubleBraiding_tensor_right_smul
    {X Y₁ Y₂ : C} {c₁ c₂ : ℂ}
    (h₁ : (β_ X Y₁).hom ≫ (β_ Y₁ X).hom = c₁ • 𝟙 (X ⊗ Y₁))
    (h₂ : (β_ X Y₂).hom ≫ (β_ Y₂ X).hom = c₂ • 𝟙 (X ⊗ Y₂)) :
    (β_ X (Y₁ ⊗ Y₂)).hom ≫ (β_ (Y₁ ⊗ Y₂) X).hom = (c₁ * c₂) • 𝟙 (X ⊗ (Y₁ ⊗ Y₂)) := by
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
  calc
    _ = (α_ X Y₁ Y₂).inv ≫ (β_ X Y₁).hom ▷ Y₂ ≫ (α_ Y₁ X Y₂).hom ≫
          Y₁ ◁ ((β_ X Y₂).hom ≫ (β_ Y₂ X).hom) ≫
          (α_ Y₁ X Y₂).inv ≫ (β_ Y₁ X).hom ▷ Y₂ ≫ (α_ X Y₁ Y₂).hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    _ = c₂ • ((α_ X Y₁ Y₂).inv ≫ ((β_ X Y₁).hom ≫ (β_ Y₁ X).hom) ▷ Y₂ ≫ (α_ X Y₁ Y₂).hom) := by
          rw [h₂, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_assoc,
            ← comp_whiskerRight_assoc]
    _ = (c₁ * c₂) • 𝟙 (X ⊗ (Y₁ ⊗ Y₂)) := by
          rw [h₁, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id,
            smul_smul, mul_comm]

omit [RigidCategory C] [PivotalCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
/-- Multiplicativity of scalar double braidings in the left tensor factor. -/
theorem doubleBraiding_tensor_left_smul
    {X₁ X₂ Y : C} {c₁ c₂ : ℂ}
    (h₁ : (β_ X₁ Y).hom ≫ (β_ Y X₁).hom = c₁ • 𝟙 (X₁ ⊗ Y))
    (h₂ : (β_ X₂ Y).hom ≫ (β_ Y X₂).hom = c₂ • 𝟙 (X₂ ⊗ Y)) :
    (β_ (X₁ ⊗ X₂) Y).hom ≫ (β_ Y (X₁ ⊗ X₂)).hom = (c₁ * c₂) • 𝟙 ((X₁ ⊗ X₂) ⊗ Y) := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  calc
    _ = (α_ X₁ X₂ Y).hom ≫ X₁ ◁ (β_ X₂ Y).hom ≫ (α_ X₁ Y X₂).inv ≫
          ((β_ X₁ Y).hom ≫ (β_ Y X₁).hom) ▷ X₂ ≫
          (α_ X₁ Y X₂).hom ≫ X₁ ◁ (β_ Y X₂).hom ≫ (α_ X₁ X₂ Y).inv := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
    _ = c₁ • ((α_ X₁ X₂ Y).hom ≫ X₁ ◁ ((β_ X₂ Y).hom ≫ (β_ Y X₂).hom) ≫ (α_ X₁ X₂ Y).inv) := by
          rw [h₁, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc,
            ← whiskerLeft_comp_assoc]
    _ = (c₁ * c₂) • 𝟙 ((X₁ ⊗ X₂) ⊗ Y) := by
          rw [h₂, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id,
            smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)] in
/-- Invariance of scalar double braidings under isomorphism in the left tensor factor. -/
theorem doubleBraiding_eq_smul_of_iso_left {X₁ X₂ Y : C} (e : X₁ ≅ X₂) {c : ℂ}
    (h : (β_ X₁ Y).hom ≫ (β_ Y X₁).hom = c • 𝟙 (X₁ ⊗ Y)) :
    (β_ X₂ Y).hom ≫ (β_ Y X₂).hom = c • 𝟙 (X₂ ⊗ Y) := by
  calc (β_ X₂ Y).hom ≫ (β_ Y X₂).hom
      = (e.inv ▷ Y ≫ e.hom ▷ Y) ≫ (β_ X₂ Y).hom ≫ (β_ Y X₂).hom := by
          rw [← comp_whiskerRight, e.inv_hom_id, id_whiskerRight, Category.id_comp]
    _ = e.inv ▷ Y ≫ ((β_ X₁ Y).hom ≫ (β_ Y X₁).hom) ≫ e.hom ▷ Y := by
          simp only [Category.assoc, braiding_naturality_left_assoc, braiding_naturality_right]
    _ = c • 𝟙 (X₂ ⊗ Y) := by
          rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← comp_whiskerRight,
            e.inv_hom_id, id_whiskerRight]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w'} C] [Fintype (SimpleClasses C)] in
/-- Invariance of scalar double braidings under isomorphism in the right tensor factor. -/
theorem doubleBraiding_eq_smul_of_iso_right {X Y₁ Y₂ : C} (e : Y₁ ≅ Y₂) {c : ℂ}
    (h : (β_ X Y₁).hom ≫ (β_ Y₁ X).hom = c • 𝟙 (X ⊗ Y₁)) :
    (β_ X Y₂).hom ≫ (β_ Y₂ X).hom = c • 𝟙 (X ⊗ Y₂) := by
  calc (β_ X Y₂).hom ≫ (β_ Y₂ X).hom
      = (X ◁ e.inv ≫ X ◁ e.hom) ≫ (β_ X Y₂).hom ≫ (β_ Y₂ X).hom := by
          rw [← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id, Category.id_comp]
    _ = X ◁ e.inv ≫ ((β_ X Y₁).hom ≫ (β_ Y₁ X).hom) ≫ X ◁ e.hom := by
          simp only [Category.assoc, braiding_naturality_right_assoc, braiding_naturality_left]
    _ = c • 𝟙 (X ⊗ Y₂) := by
          rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← whiskerLeft_comp,
            e.inv_hom_id, whiskerLeft_id]

omit [PivotalCategory C] [Fintype (SimpleClasses C)] in
private lemma doubleBraiding_pow_invertible
    [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{w'} ℂ C) (Y : C) {c : ℂ}
    (h : (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = c • 𝟙 (g.1.repr ⊗ Y)) :
    ∀ k : ℕ, (β_ (g ^ k).1.repr Y).hom ≫ (β_ Y (g ^ k).1.repr).hom =
      c ^ k • 𝟙 ((g ^ k).1.repr ⊗ Y)
  | 0 => by
    have h1 : (g ^ 0).1.repr ≅ 𝟙_ C := by
      rw [pow_zero]
      exact eqToIso (congrArg SimpleClasses.repr (invertibleSimpleClasses_one_val ℂ)) ≪≫
        SimpleClasses.classOfReprIso (𝟙_ C)
    have hunit : (β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom = (1 : ℂ) • 𝟙 (𝟙_ C ⊗ Y) := by
      rw [one_smul]; simp
    simpa [pow_zero] using doubleBraiding_eq_smul_of_iso_left h1.symm hunit
  | k + 1 => by
    have ih := doubleBraiding_pow_invertible g Y h k
    have hmul : (g ^ (k + 1)).1.repr ≅ (g ^ k).1.repr ⊗ g.1.repr := by
      rw [pow_succ]; exact invertibleSimpleClassesMulReprIso ℂ (g ^ k) g
    have ht := doubleBraiding_tensor_left_smul ih h
    simpa [pow_succ] using doubleBraiding_eq_smul_of_iso_left hmul.symm ht

omit [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]
  [Fintype (SimpleClasses C)] in
private lemma doubleBraiding_biproduct_right {X Y : C}
    (hS : ∀ S : SimpleClasses C,
      (β_ X S.repr).hom ≫ (β_ S.repr X).hom = 𝟙 (X ⊗ S.repr)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  obtain ⟨ι, hι, f, hf, _, ⟨eY⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
  let _ := hι; let _ := hf
  have hf_id (i : ι) : (β_ X (f i)).hom ≫ (β_ (f i) X).hom = 𝟙 (X ⊗ f i) := by
    have h := doubleBraiding_eq_smul_of_iso_right (SimpleClasses.classOfReprIso (f i))
      (by rw [one_smul]; exact hS (SimpleClasses.classOf (f i)))
    simpa using h
  have hbip : (β_ X (⨁ f)).hom ≫ (β_ (⨁ f) X).hom = 𝟙 (X ⊗ ⨁ f) := by
    let eB := (MonoidalCategory.tensorLeft X).mapBiproduct f
    rw [← cancel_epi eB.inv]
    apply biproduct.hom_ext'
    intro i
    have hι : biproduct.ι ((MonoidalCategory.tensorLeft X).obj ∘ f) i ≫ eB.inv =
        X ◁ biproduct.ι f i := by
      rw [Functor.mapBiproduct_inv, biproduct.ι_desc]; rfl
    have h1 : eB.inv ≫ 𝟙 (X ⊗ ⨁ f) = eB.inv := Category.comp_id _
    rw [h1, ← Category.assoc, hι, braiding_naturality_right_assoc,
      braiding_naturality_left, reassoc_of% (hf_id i)]
  have hY := doubleBraiding_eq_smul_of_iso_right eY.symm (by rw [one_smul]; exact hbip)
  simpa using hY

/-- A unit in `ℂˣ` whose `m`-th and `n`-th powers equal `1` for coprime `m, n` is `1`. -/
theorem unit_eq_one_of_pow_eq_one_coprime {u : ℂˣ} {m n : ℕ}
    (hm : u ^ m = 1) (hn : u ^ n = 1) (hcop : Nat.Coprime m n) : u = 1 := by
  have hord_m : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hm
  have hord_n : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hn
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hord_m hord_n)

omit [PivotalCategory C] [Fintype (SimpleClasses C)] in
/-- An invertible simple object `g` of order `m` in `G(C)` with `Nat.Coprime m |U(C)|`
double-braids trivially with every object of `C`. -/
theorem braiding_comp_braiding_eq_id_of_coprime_order_grading
    [Finite (SimpleClasses C)]
    (g : InvertibleSimpleClasses.{w'} ℂ C) {m : ℕ} (hm : g ^ m = 1)
    (hcop : Nat.Coprime m (Nat.card (universalGradingGroup C))) (X : C) :
    (β_ g.1.repr X).hom ≫ (β_ X g.1.repr).hom = 𝟙 (g.1.repr ⊗ X) := by
  classical
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  have hex (S : SimpleClasses C) :
      ∃ c : ℂˣ, (β_ g.1.repr S.repr).hom ≫ (β_ S.repr g.1.repr).hom =
        (c : ℂ) • 𝟙 (g.1.repr ⊗ S.repr) := by
    have _ : Simple (g.1.repr ⊗ S.repr) := simple_tensorObj_of_invertible_left g S.repr
    exact doubleBraiding_eq_smul_of_simple_tensor
  choose χ hχ using hex
  have hmul : ∀ (S T U : SimpleClasses C) (f : U.repr ⟶ S.repr ⊗ T.repr),
      f ≠ 0 → χ U = χ S * χ T := by
    intro S T U f hf
    have hdb : (β_ g.1.repr (S.repr ⊗ T.repr)).hom ≫ (β_ (S.repr ⊗ T.repr) g.1.repr).hom =
        ((χ S * χ T : ℂˣ) : ℂ) • 𝟙 (g.1.repr ⊗ (S.repr ⊗ T.repr)) := by
      simpa using doubleBraiding_tensor_right_smul (hχ S) (hχ T)
    have hnat : (g.1.repr ◁ f) ≫ (β_ g.1.repr (S.repr ⊗ T.repr)).hom ≫
        (β_ (S.repr ⊗ T.repr) g.1.repr).hom =
        ((β_ g.1.repr U.repr).hom ≫ (β_ U.repr g.1.repr).hom) ≫ (g.1.repr ◁ f) := by
      rw [braiding_naturality_right_assoc, braiding_naturality_left, Category.assoc]
    rw [hdb, hχ U, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at hnat
    have hgf_ne : g.1.repr ◁ f ≠ 0 := by
      intro h0
      have h1 : (g.1.reprᘁ ⊗ g.1.repr) ◁ f = 0 := by
        calc (g.1.reprᘁ ⊗ g.1.repr) ◁ f
            = (α_ g.1.reprᘁ g.1.repr U.repr).hom ≫ g.1.reprᘁ ◁ (g.1.repr ◁ f) ≫
                (α_ g.1.reprᘁ g.1.repr (S.repr ⊗ T.repr)).inv := by monoidal
          _ = 0 := by rw [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
      obtain ⟨e0⟩ := (isInvertibleSimpleClass_iff_nonempty_iso_unit ℂ g.1).mp g.2
      let e : g.1.reprᘁ ⊗ g.1.repr ≅ 𝟙_ C := β_ g.1.reprᘁ g.1.repr ≪≫ e0
      have h2 : f = 0 := by
        calc f = (λ_ U.repr).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ (S.repr ⊗ T.repr)).hom := by monoidal
          _ = (λ_ U.repr).inv ≫ (e.inv ▷ U.repr ≫ (g.1.reprᘁ ⊗ g.1.repr) ◁ f ≫
                e.hom ▷ (S.repr ⊗ T.repr)) ≫ (λ_ (S.repr ⊗ T.repr)).hom := by
              rw [whisker_exchange, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight,
                Category.id_comp]
          _ = 0 := by rw [h1, zero_comp, comp_zero, zero_comp, comp_zero]
      exact hf h2
    have hval : ((χ U : ℂˣ) : ℂ) = ((χ S * χ T : ℂˣ) : ℂ) :=
      smul_left_injective ℂ hgf_ne hnat.symm
    exact Units.ext hval
  let φ : universalGradingGroup C →* ℂˣ := universalGradingGroup.lift χ hmul
  have hS_one (S : SimpleClasses C) : χ S = 1 := by
    have hpow_m : (χ S) ^ m = 1 := by
      have hpm := doubleBraiding_pow_invertible g S.repr (hχ S) m
      have h1 : (g ^ m).1.repr ≅ 𝟙_ C :=
        eqToIso (congrArg SimpleClasses.repr (congrArg Subtype.val hm)) ≪≫
          eqToIso (congrArg SimpleClasses.repr (invertibleSimpleClasses_one_val ℂ)) ≪≫
          SimpleClasses.classOfReprIso (𝟙_ C)
      have hunit : (β_ (g ^ m).1.repr S.repr).hom ≫ (β_ S.repr (g ^ m).1.repr).hom =
          (1 : ℂ) • 𝟙 ((g ^ m).1.repr ⊗ S.repr) :=
        doubleBraiding_eq_smul_of_iso_left h1.symm (by rw [one_smul]; simp)
      rw [hunit] at hpm
      have hne_id : 𝟙 ((g ^ m).1.repr ⊗ S.repr) ≠ 0 := by
        have _ : Simple ((g ^ m).1.repr ⊗ S.repr) :=
          simple_tensorObj_of_invertible_left (g ^ m) S.repr
        exact CategoryTheory.id_ne_zero _
      have hval : (((χ S) ^ m : ℂˣ) : ℂ) = (1 : ℂ) := by
        simpa using (smul_left_injective ℂ hne_id hpm).symm
      exact Units.ext hval
    have hpow_u : (χ S) ^ Nat.card (universalGradingGroup C) = 1 := by
      have hφ : φ (universalGradingGroup.degree S) = χ S := universalGradingGroup.lift_degree _ _ S
      let _ : Fintype (universalGradingGroup C) := Fintype.ofFinite _
      rw [← hφ, ← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
    exact unit_eq_one_of_pow_eq_one_coprime hpow_m hpow_u hcop
  refine doubleBraiding_biproduct_right fun S ↦ ?_
  rw [hχ S, hS_one S, Units.val_one, one_smul]

omit [Fintype (SimpleClasses C)] in
/-- In a complex braided fusion category with canonical positive pivotal structure, the ribbon
twist of an invertible simple object `g` with `(β_ g g).hom = c • 𝟙 (g ⊗ g)` is `c • 𝟙 g`. -/
theorem twist_hom_eq_selfBraiding_of_invertible
    [Finite (SimpleClasses C)]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (g : C) [Simple g] (hg_fp : TauCeti.frobeniusPerronDim.{w'} ℂ g = 1)
    {c : ℂˣ} (hg_braid : (β_ g g).hom = (c : ℂ) • 𝟙 (g ⊗ g)) :
    (balancedOfBraidedPivotal C).twist.hom.app g = (c : ℂ) • 𝟙 g := by
  let _ : SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun Y _ ↦ hpos Y)
  let B := balancedOfBraidedPivotal C
  let loop : 𝟙_ C ⟶ 𝟙_ C := η_ g gᘁ ≫ (β_ g gᘁ).hom ≫ ε_ g gᘁ
  let d : ℂ := endAlgEquivOfSimple ℂ (𝟙_ C) (End.of loop)
  have hloop : loop = d • 𝟙 (𝟙_ C) := (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of loop)).symm
  have hd_eq : d = (c⁻¹ : ℂˣ) := by
    have hcalc : (c : ℂ) • (g ◁ loop) = 𝟙 (g ⊗ 𝟙_ C) := by
      have h1 : (g ◁ η_ g gᘁ) ≫ (α_ g g gᘁ).inv ≫ (β_ g g).hom ▷ gᘁ ≫ (α_ g g gᘁ).hom ≫
          (g ◁ (β_ g gᘁ).hom) ≫ (α_ g gᘁ g).inv ≫ (α_ g gᘁ g).hom ≫ (g ◁ ε_ g gᘁ) =
          𝟙 (g ⊗ 𝟙_ C) := by
        have hbraid : (α_ g g gᘁ).inv ≫ (β_ g g).hom ▷ gᘁ ≫ (α_ g g gᘁ).hom ≫
            (g ◁ (β_ g gᘁ).hom) ≫ (α_ g gᘁ g).inv = (β_ g (g ⊗ gᘁ)).hom :=
          (braiding_tensor_right_hom g g gᘁ).symm
        have hbg1 : (β_ g (𝟙_ C)).hom = (ρ_ g).hom ≫ (λ_ g).inv := by
          rw [Iso.eq_comp_inv]; exact braiding_leftUnitor g
        calc
          _ = (g ◁ η_ g gᘁ) ≫ (β_ g (g ⊗ gᘁ)).hom ≫ (α_ g gᘁ g).hom ≫ (g ◁ ε_ g gᘁ) := by
                simp only [Category.assoc, ← hbraid]
          _ = (β_ g (𝟙_ C)).hom ≫ η_ g gᘁ ▷ g ≫ (α_ g gᘁ g).hom ≫ (g ◁ ε_ g gᘁ) := by
                rw [braiding_naturality_right_assoc]
          _ = (ρ_ g).hom ≫ (λ_ g).inv ≫ (λ_ g).hom ≫ (ρ_ g).inv := by
                rw [hbg1, Category.assoc, ExactPairing.evaluation_coevaluation g gᘁ]
          _ = 𝟙 (g ⊗ 𝟙_ C) := by simp
      rw [hg_braid, MonoidalLinear.smul_whiskerRight] at h1
      simpa only [loop, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id_assoc, id_whiskerRight, Category.id_comp, Linear.comp_smul,
        Linear.smul_comp] using h1
    rw [hloop, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, smul_smul] at hcalc
    have _ : Simple (g ⊗ 𝟙_ C) := Simple.of_iso (ρ_ g)
    have hval : (c : ℂ) * d = 1 :=
      smul_left_injective ℂ (CategoryTheory.id_ne_zero (g ⊗ 𝟙_ C)) (by simpa using hcalc)
    calc d = ((c⁻¹ : ℂˣ) : ℂ) * ((c : ℂ) * d) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((c⁻¹ : ℂˣ) : ℂ) := by rw [hval, mul_one]
  let f_inv : g ⟶ g := B.twist.inv.app g
  let t_g : ℂ := endAlgEquivOfSimple ℂ g (End.of f_inv)
  have ht_g : f_inv = t_g • 𝟙 g :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of f_inv)).symm
  have htr : TauCeti.rightTrace f_inv = loop := by
    change TauCeti.rightTrace ((balancedOfBraidedPivotal C).twist.inv.app g) = loop
    rw [TauCeti.rightTrace_eq_pivotalIsoApp, balancedOfBraidedPivotal_twist_inv_app]
    dsimp only [Functor.id_obj]
    rw [← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      TauCeti.drinfeldIso_hom_comp_evaluation]
  have htr2 : TauCeti.rightTrace f_inv = t_g • 𝟙 (𝟙_ C) := by
    rw [ht_g, TauCeti.rightTrace_smul, TauCeti.rightTrace_id, ← TauCeti.leftDim_eq_rightDim,
      hpos g, hg_fp, Complex.ofReal_one, one_smul]
  have ht_eq : t_g = (c⁻¹ : ℂˣ) := by
    rw [htr2, hloop, hd_eq] at htr
    exact smul_left_injective ℂ (CategoryTheory.id_ne_zero (𝟙_ C)) htr
  let f_hom : g ⟶ g := B.twist.hom.app g
  have hcomp : f_hom ≫ f_inv = 𝟙 g := by
    change B.twist.hom.app g ≫ B.twist.inv.app g = 𝟙 g
    rw [← NatTrans.comp_app, B.twist.hom_inv_id, NatTrans.id_app]; rfl
  calc f_hom = f_hom ≫ (((c⁻¹ : ℂˣ) : ℂ) • 𝟙 g) ≫ ((c : ℂ) • 𝟙 g) := by
          simp only [Linear.comp_smul, Category.comp_id,
            smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    _ = (f_hom ≫ f_inv) ≫ ((c : ℂ) • 𝟙 g) := by rw [Category.assoc, ht_g, ht_eq]
    _ = (c : ℂ) • 𝟙 g := by rw [hcomp, Category.id_comp]

omit [Fintype (SimpleClasses C)] in
/-- **Fermion freeness**: if `g` is a transparent invertible simple object with self-braiding
`(β_ g g).hom = -𝟙 (g ⊗ g)` in a complex braided fusion category with canonical positive pivotal
structure, then `g ⊗ X ≇ X` for every simple object `X`. -/
theorem not_nonempty_iso_tensor_of_fermion
    [Finite (SimpleClasses C)]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (g : C) [Simple g] (hg_fp : TauCeti.frobeniusPerronDim.{w'} ℂ g = 1)
    (hg_trans : ∀ Y : C, (β_ g Y).hom ≫ (β_ Y g).hom = 𝟙 (g ⊗ Y))
    (hg_ferm : (β_ g g).hom = -𝟙 (g ⊗ g))
    (X : C) [Simple X] :
    ¬ Nonempty (g ⊗ X ≅ X) := by
  let _ : SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun Y _ ↦ hpos Y)
  let B := balancedOfBraidedPivotal C
  have htwist_g : B.twist.hom.app g = -𝟙 g := by
    have h := twist_hom_eq_selfBraiding_of_invertible hpos g hg_fp (c := -1)
      (by simpa using hg_ferm)
    simpa using h
  let fX : X ⟶ X := B.twist.hom.app X
  let t_X : ℂ := endAlgEquivOfSimple ℂ X (End.of fX)
  have ht_X : fX = t_X • 𝟙 X :=
    (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of fX)).symm
  have ht_X_ne : t_X ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht_X
    have h1 : 𝟙 X = 0 := by
      calc 𝟙 X = fX ≫ B.twist.inv.app X := by
              change 𝟙 X = B.twist.hom.app X ≫ B.twist.inv.app X
              rw [← NatTrans.comp_app, B.twist.hom_inv_id, NatTrans.id_app]; rfl
        _ = 0 := by rw [ht_X, zero_comp]
    exact CategoryTheory.id_ne_zero X h1
  have htwist_gX : B.twist.hom.app (g ⊗ X) = (-t_X) • 𝟙 (g ⊗ X) := by
    have hbal := B.twist_tensor g X
    dsimp only [Functor.id_obj] at hbal
    change B.twist.hom.app (g ⊗ X) =
      (B.twist.hom.app g ⊗ₘ fX) ≫ (β_ g X).hom ≫ (β_ X g).hom at hbal
    rw [htwist_g, ht_X, hg_trans X] at hbal
    calc B.twist.hom.app (g ⊗ X) = (-𝟙 g) ⊗ₘ (t_X • 𝟙 X) := hbal.trans (Category.comp_id _)
      _ = (-t_X) • 𝟙 (g ⊗ X) := by
          rw [show (-𝟙 g) = (-1 : ℂ) • 𝟙 g by simp, smul_tensorHom, tensorHom_smul,
            id_tensorHom_id, smul_smul, neg_one_mul]
  rintro ⟨e⟩
  have hnat := (B.twist.hom.naturality e.hom).symm
  dsimp only [Functor.id_obj, Functor.id_map] at hnat
  change B.twist.hom.app (g ⊗ X) ≫ e.hom = e.hom ≫ fX at hnat
  rw [htwist_gX, ht_X, Linear.smul_comp, Linear.comp_smul] at hnat
  have hidL : 𝟙 (g ⊗ X) ≫ e.hom = e.hom := Category.id_comp _
  have hidR : e.hom ≫ 𝟙 X = e.hom := Category.comp_id _
  rw [hidL, hidR] at hnat
  have _ : Simple (g ⊗ X) := Simple.of_iso e
  have he_ne : e.hom ≠ 0 := fun h0 ↦
    CategoryTheory.id_ne_zero (g ⊗ X) (by rw [← e.hom_inv_id, h0, zero_comp])
  have hteq : -t_X = t_X := smul_left_injective ℂ he_ne hnat
  have ht0 : t_X = 0 := by
    have h2 : (2 : ℂ) * t_X = 0 := by linear_combination -hteq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact ht_X_ne ht0

omit [Fintype (SimpleClasses C)] in
private lemma selfBraiding_homomorphism
    [Finite (SimpleClasses C)]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (G_trans : Subgroup (InvertibleSimpleClasses.{w'} ℂ C))
    (htrans : ∀ g ∈ G_trans, ∀ Y : C,
      (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y)) :
    ∃ c : G_trans →* ℂˣ,
      (∀ g : G_trans,
        (β_ g.1.1.repr g.1.1.repr).hom = (c g : ℂ) • 𝟙 (g.1.1.repr ⊗ g.1.1.repr)) ∧
      (∀ g : G_trans, c g * c g = 1) := by
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  let _ : SphericalCategory C :=
    TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun Y _ ↦ hpos Y)
  let B := balancedOfBraidedPivotal C
  have hex (g : G_trans) :
      ∃ u : ℂˣ, (β_ g.1.1.repr g.1.1.repr).hom = (u : ℂ) • 𝟙 (g.1.1.repr ⊗ g.1.1.repr) ∧
        u * u = 1 := by
    have _ : Simple (g.1.1.repr ⊗ g.1.1.repr) :=
      simple_tensorObj_of_isInvertibleSimpleClass ℂ g.1.2 g.1.2
    let f := (β_ g.1.1.repr g.1.1.repr).hom
    let s : ℂ := endAlgEquivOfSimple ℂ (g.1.1.repr ⊗ g.1.1.repr) (End.of f)
    have hf : f = s • 𝟙 (g.1.1.repr ⊗ g.1.1.repr) :=
      (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of f)).symm
    have hsq : f ≫ f = 𝟙 (g.1.1.repr ⊗ g.1.1.repr) := htrans g.1 g.2 g.1.1.repr
    rw [hf, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at hsq
    have hs2 : s * s = 1 :=
      smul_left_injective ℂ (CategoryTheory.id_ne_zero _) (by simpa using hsq)
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hs2; exact zero_ne_one hs2
    exact ⟨Units.mk0 s hs_ne, hf, Units.ext hs2⟩
  choose u hu_eq hu_sq using hex
  have htw (g : G_trans) : B.twist.hom.app g.1.1.repr = (u g : ℂ) • 𝟙 g.1.1.repr :=
    twist_hom_eq_selfBraiding_of_invertible hpos g.1.1.repr g.1.2 (hu_eq g)
  have hmul : ∀ g h : G_trans, u (g * h) = u g * u h := by
    intro g h
    have hbal := B.twist_tensor g.1.1.repr h.1.1.repr
    dsimp only [Functor.id_obj] at hbal
    change B.twist.hom.app (g.1.1.repr ⊗ h.1.1.repr) =
      (B.twist.hom.app g.1.1.repr ⊗ₘ B.twist.hom.app h.1.1.repr) ≫
        (β_ g.1.1.repr h.1.1.repr).hom ≫ (β_ h.1.1.repr g.1.1.repr).hom at hbal
    rw [htw g, htw h, htrans g.1 g.2 h.1.1.repr] at hbal
    replace hbal := hbal.trans (Category.comp_id _)
    rw [smul_tensorHom, tensorHom_smul, smul_smul] at hbal
    have hid :
        (𝟙 g.1.1.repr ⊗ₘ 𝟙 h.1.1.repr) = 𝟙 (g.1.1.repr ⊗ h.1.1.repr) := id_tensorHom_id _ _
    rw [hid] at hbal
    let e : (g * h).1.1.repr ≅ g.1.1.repr ⊗ h.1.1.repr :=
      invertibleSimpleClassesMulReprIso ℂ g.1 h.1
    have hnat := (B.twist.hom.naturality e.hom).symm
    dsimp only [Functor.id_obj, Functor.id_map] at hnat
    change B.twist.hom.app (g * h).1.1.repr ≫ e.hom =
      e.hom ≫ B.twist.hom.app (g.1.1.repr ⊗ h.1.1.repr) at hnat
    rw [htw (g * h), hbal, Linear.smul_comp, Linear.comp_smul] at hnat
    have hidL : 𝟙 (g * h).1.1.repr ≫ e.hom = e.hom := Category.id_comp _
    have hidR : e.hom ≫ 𝟙 (g.1.1.repr ⊗ h.1.1.repr) = e.hom := Category.comp_id _
    rw [hidL, hidR] at hnat
    have he_ne : e.hom ≠ 0 := fun h0 ↦
      CategoryTheory.id_ne_zero _ (by rw [← e.hom_inv_id, h0, zero_comp])
    exact Units.ext (smul_left_injective ℂ he_ne hnat)
  refine ⟨MonoidHom.mk' u hmul, hu_eq, hu_sq⟩

private lemma two_dvd_sum_of_free_involution {α : Type*}
    (τ : α → α) (m : α → ℕ)
    (hτ_inv : ∀ x, τ (τ x) = x) (hτ_ne : ∀ x, τ x ≠ x) (hτ_m : ∀ x, m (τ x) = m x) :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n → (∀ x ∈ s, τ x ∈ s) → 2 ∣ ∑ x ∈ s, m x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hinv
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let s' := (s.erase x).erase (τ x)
      have hτx : τ x ∈ s.erase x := Finset.mem_erase.mpr ⟨hτ_ne x, hinv x hx⟩
      have hsum_s : ∑ y ∈ s, m y = m x + m (τ x) + ∑ y ∈ s', m y := by
        rw [← Finset.add_sum_erase s _ hx, ← Finset.add_sum_erase (s.erase x) _ hτx, add_assoc]
      have hcard_s' : s'.card < n := by
        have h1 : s'.card = (s.erase x).card - 1 := Finset.card_erase_of_mem hτx
        have h2 : (s.erase x).card = s.card - 1 := Finset.card_erase_of_mem hx
        have h3 : 2 ≤ s.card := by
          have hsub : ({x, τ x} : Finset _) ⊆ s := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hx
            · exact hinv x hx
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (hτ_ne x).symm] at hc
        omega
      have hinv_s' : ∀ y ∈ s', τ y ∈ s' := by
        intro y hy
        simp only [s', Finset.mem_erase] at hy ⊢
        refine ⟨fun h1 ↦ hy.2.1 (by rw [← hτ_inv y, h1, hτ_inv]),
          fun h2 ↦ hy.1 (by rw [← hτ_inv y, h2]), hinv y hy.2.2⟩
      have hih := ih s'.card hcard_s' s' rfl hinv_s'
      rw [hsum_s, hτ_m x, ← two_mul]
      exact dvd_add (dvd_mul_right 2 _) hih

private lemma two_dvd_card_ker_selfBraiding
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (D : ObjectProperty C) [IsFusionSubcategory D]
    {b : ℕ} (hb2 : 2 ≤ b)
    (hdimD : let _ := fullSubcategoryRigidCategory D
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ D.FullSubcategory = ((2 ^ b : ℕ) : ℝ))
    (GD : Subgroup (InvertibleSimpleClasses.{w'} ℂ C))
    (hGD_mem : ∀ g : GD, D g.1.1.repr)
    (hcard_GD : let _ := fullSubcategoryRigidCategory D
      Nat.card GD = Nat.card (InvertibleSimpleClasses.{w'} ℂ D.FullSubcategory))
    (hGD_dvd : Nat.card GD ∣ (2 ^ b) ^ 2)
    (h2_dvd_GD : 2 ∣ Nat.card GD)
    (htrans : ∀ g ∈ GD, ∀ Y : C,
      (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y))
    (c : GD →* ℂˣ)
    (hc_eq : ∀ g : GD,
      (β_ g.1.1.repr g.1.1.repr).hom = (c g : ℂ) • 𝟙 (g.1.1.repr ⊗ g.1.1.repr))
    (hc_sq : ∀ g : GD, c g * c g = 1) :
    2 ∣ Nat.card c.ker := by
  classical
  let _ := fullSubcategoryRigidCategory D
  let _ := fullSubcategoryPivotalCategory D
  have hposD : ∀ X : D.FullSubcategory,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ D.FullSubcategory) :=
    fun X ↦ by
      apply ObjectProperty.hom_ext
      rw [leftDim_fullSubcategory D X, hpos X.obj, frobeniusPerronDim_fullSubcategory_eq D ℂ X]; rfl
  by_contra hnot2
  have hker_dvd_GD : Nat.card c.ker ∣ Nat.card GD := Subgroup.card_subgroup_dvd_card c.ker
  have hker_pow : Nat.card c.ker ∣ 2 ^ (b * 2) := by
    rw [← pow_mul] at hGD_dvd
    exact hker_dvd_GD.trans hGD_dvd
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hker_pow
  have hr0 : r = 0 := by
    by_contra hr_ne
    exact hnot2 (by rw [hr]; exact dvd_pow_self 2 hr_ne)
  have hker1 : Nat.card c.ker = 1 := by rw [hr, hr0, pow_zero]
  have hrange_le : Nat.card c.range ≤ 2 := by
    have hsub : ∀ y : c.range, y.1 = 1 ∨ y.1 = -1 := fun ⟨y, x, hx⟩ ↦ by
      have hsq : ((y : ℂˣ) : ℂ) ^ 2 = 1 := by
        rw [← hx, sq, ← Units.val_mul, hc_sq x, Units.val_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext hm1)
    have hne1 : (-1 : ℂˣ) ≠ 1 := fun h0 ↦ by
      have h1 : (-1 : ℂ) = 1 := congrArg Units.val h0
      norm_num at h1
    let _ : Fintype c.range := Fintype.ofFinite _
    have hcard : Fintype.card c.range ≤ Fintype.card Bool := by
      refine Fintype.card_le_of_injective (fun y : c.range ↦ decide (y.1 = 1)) ?_
      intro y₁ y₂ h
      dsimp only at h
      apply Subtype.ext
      rcases hsub y₁ with h1 | h1 <;> rcases hsub y₂ with h2 | h2
      · rw [h1, h2]
      · simp [h1, h2, hne1] at h
      · simp [h1, h2, hne1] at h
      · rw [h1, h2]
    rw [Nat.card_eq_fintype_card]
    exact hcard.trans (by decide)
  have hmul_card : Nat.card c.range * Nat.card c.ker = Nat.card GD := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange c).toEquiv, ← Subgroup.index_eq_card,
      mul_comm]
    exact Subgroup.card_mul_index c.ker
  rw [hker1, mul_one] at hmul_card
  have hGD2 : Nat.card GD = 2 := by
    have hpos_GD : 0 < Nat.card GD := Nat.card_pos
    obtain ⟨k, hk⟩ := h2_dvd_GD
    omega
  have hex_f : ∃ f : GD, c f ≠ 1 := by
    by_contra hall
    push Not at hall
    have htop : c.ker = ⊤ := by ext x; simp [hall x]
    rw [htop, Subgroup.card_top, hGD2] at hker1
    omega
  obtain ⟨f, hf_ne⟩ := hex_f
  have hcf : c f = -1 := by
    have hsq : ((c f : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [sq, ← Units.val_mul, hc_sq f, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact (hf_ne (Units.ext h1)).elim
    · exact Units.ext hm1
  have hf_sq : f * f = 1 := by
    have h2 : f ^ 2 = 1 := by
      let _ : Fintype GD := Fintype.ofFinite _
      rw [← hGD2, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    simpa [sq] using h2
  have hferm : (β_ f.1.1.repr f.1.1.repr).hom = -𝟙 (f.1.1.repr ⊗ f.1.1.repr) := by
    rw [hc_eq f, hcf, Units.val_neg, Units.val_one, neg_one_smul]
  have hWI_D : IsWeaklyIntegral.{w'} ℂ D.FullSubcategory := ⟨2 ^ b, hdimD⟩
  have hsq (S : SimpleClasses D.FullSubcategory) :
      ∃ m : ℕ, TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 = (m : ℝ) :=
    (exists_nat_eq_sq_frobeniusPerronDim_of_isWeaklyIntegral hWI_D S).imp fun _ h ↦ h.2
  choose m hm using hsq
  have hsum_nat : ∑ S : SimpleClasses D.FullSubcategory, m S = 2 ^ b := by
    have hR : ((∑ S : SimpleClasses D.FullSubcategory, m S : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← hdimD, TauCeti.frobeniusPerronGlobalDim_def]
      exact Finset.sum_congr rfl fun S _ ↦ (hm S).symm
    exact_mod_cast hR
  let invF := Finset.univ.filter
    (fun S : SimpleClasses D.FullSubcategory ↦ IsInvertibleSimpleClass.{w'} ℂ S)
  let nonF := Finset.univ.filter
    (fun S : SimpleClasses D.FullSubcategory ↦ ¬ IsInvertibleSimpleClass.{w'} ℂ S)
  have hsplit : ∑ S ∈ invF, m S + ∑ S ∈ nonF, m S = 2 ^ b := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_nat]
  have hinv_sum : ∑ S ∈ invF, m S = 2 := by
    have h1 : ∀ S ∈ invF, m S = 1 := fun S hS ↦ by
      have hS' : TauCeti.frobeniusPerronDim.{w'} ℂ S.repr = 1 := (Finset.mem_filter.mp hS).2
      have hR : (m S : ℝ) = (1 : ℕ) := by rw [← hm S, hS']; norm_num
      exact_mod_cast hR
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hcard_GD, hGD2]
  let fD : D.FullSubcategory := ⟨f.1.1.repr, hGD_mem f⟩
  have _ : Simple fD := (simple_iff_simple_obj fD).2 inferInstance
  have hfD_inv : TauCeti.frobeniusPerronDim.{w'} ℂ fD = 1 := by
    rw [frobeniusPerronDim_fullSubcategory_eq D ℂ fD]; exact f.1.2
  have hsimple_fS (S : SimpleClasses D.FullSubcategory) : Simple (fD ⊗ S.repr) := by
    have h1 : IsInvertibleSimpleClass.{w'} ℂ (SimpleClasses.classOf fD) := by
      change TauCeti.frobeniusPerronDim.{w'} ℂ (SimpleClasses.classOf fD).repr = 1
      rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso fD)]
      exact hfD_inv
    let gD : InvertibleSimpleClasses.{w'} ℂ D.FullSubcategory := ⟨SimpleClasses.classOf fD, h1⟩
    have _ : Simple (gD.1.repr ⊗ S.repr) := simple_tensorObj_of_invertible_left gD S.repr
    exact Simple.of_iso (tensorIso (SimpleClasses.classOfReprIso fD).symm (Iso.refl S.repr))
  let τ : SimpleClasses D.FullSubcategory → SimpleClasses D.FullSubcategory := fun S ↦
    let _ := hsimple_fS S
    SimpleClasses.classOf (fD ⊗ S.repr)
  have hτ_fp (S : SimpleClasses D.FullSubcategory) : m (τ S) = m S := by
    let _ := hsimple_fS S
    have hR : (m (τ S) : ℝ) = (m S : ℝ) := by
      rw [← hm (τ S), ← hm S]
      dsimp only [τ]
      rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _),
        TauCeti.frobeniusPerronDim_tensorObj, hfD_inv, one_mul]
    exact_mod_cast hR
  have hτ_mem (S : SimpleClasses D.FullSubcategory) (hS : S ∈ nonF) : τ S ∈ nonF := by
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, fun hinv ↦ hS.2 ?_⟩
    let _ := hsimple_fS S
    have h1 : TauCeti.frobeniusPerronDim.{w'} ℂ (τ S).repr = 1 := hinv
    dsimp only [τ] at h1
    rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso _),
      TauCeti.frobeniusPerronDim_tensorObj, hfD_inv, one_mul] at h1
    exact h1
  have hτ_ne (S : SimpleClasses D.FullSubcategory) : τ S ≠ S := by
    let _ := hsimple_fS S
    intro heq
    obtain ⟨iso⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp
      (heq.trans (SimpleClasses.classOf_repr S).symm)
    have _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).1 inferInstance
    exact not_nonempty_iso_tensor_of_fermion hpos f.1.1.repr f.1.2
      (htrans f.1 f.2) hferm S.repr.obj ⟨D.ι.mapIso iso⟩
  have hfD_sq_iso : fD ⊗ fD ≅ 𝟙_ D.FullSubcategory := by
    have h1 : f.1.1.repr ⊗ f.1.1.repr ≅ 𝟙_ C :=
      (invertibleSimpleClassesMulReprIso ℂ f.1 f.1).symm ≪≫
        eqToIso (congrArg (fun x : GD ↦ x.1.1.repr) hf_sq) ≪≫
        eqToIso (congrArg SimpleClasses.repr (invertibleSimpleClasses_one_val ℂ)) ≪≫
        SimpleClasses.classOfReprIso (𝟙_ C)
    exact D.isoMk h1
  have hτ_inv (S : SimpleClasses D.FullSubcategory) : τ (τ S) = S := by
    let _ := hsimple_fS S; let _ := hsimple_fS (τ S)
    conv_rhs => rw [← SimpleClasses.classOf_repr S]
    rw [SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨tensorIso (Iso.refl fD) (SimpleClasses.classOfReprIso (fD ⊗ S.repr)) ≪≫
      (α_ fD fD S.repr).symm ≪≫ tensorIso hfD_sq_iso (Iso.refl S.repr) ≪≫ λ_ S.repr⟩
  have hm_even (S : SimpleClasses D.FullSubcategory) (hS : S ∈ nonF) : 2 ∣ m S := by
    have hnot : ¬ IsInvertibleSimpleClass.{w'} ℂ S := (Finset.mem_filter.mp hS).2
    have hgt1 : 1 < m S := by
      have hge : 1 ≤ TauCeti.frobeniusPerronDim.{w'} ℂ S.repr :=
        TauCeti.one_le_frobeniusPerronDim ℂ (Simple.not_isZero S.repr)
      have hne : TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ≠ 1 := hnot
      have hgtR : (1 : ℝ) < (m S : ℝ) := by
        rw [← hm S]
        have hlt : (1 : ℝ) < TauCeti.frobeniusPerronDim.{w'} ℂ S.repr :=
          lt_of_le_of_ne hge hne.symm
        nlinarith
      exact_mod_cast hgtR
    have hdvd : m S ∣ (2 ^ b) ^ 2 := sq_frobeniusPerronDim_dvd_sq hposD hdimD S (hm S)
    rw [← pow_mul] at hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hk_pos : 0 < k := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, pow_zero] at hk; omega
    rw [hk]; exact dvd_pow_self 2 hk_pos.ne'
  have h4_dvd_nonF : 4 ∣ ∑ S ∈ nonF, m S := by
    have h2h : 2 ∣ ∑ S ∈ nonF, (m S / 2) :=
      two_dvd_sum_of_free_involution τ (fun S ↦ m S / 2) hτ_inv hτ_ne
        (fun S ↦ congrArg (· / 2) (hτ_fp S)) nonF.card nonF rfl hτ_mem
    have heq : ∑ S ∈ nonF, m S = 2 * ∑ S ∈ nonF, (m S / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS ↦ (Nat.mul_div_cancel' (hm_even S hS)).symm
    rw [heq]
    obtain ⟨t, ht⟩ := h2h
    exact ⟨t, by rw [ht]; ring⟩
  have h4_dvd_2b : 4 ∣ 2 ^ b := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hb2
    rw [pow_add]; exact dvd_mul_right 4 (2 ^ r)
  rw [hinv_sum] at hsplit
  have h4_dvd_2 : 4 ∣ 2 := (Nat.dvd_add_left h4_dvd_nonF).mp (hsplit.symm ▸ h4_dvd_2b)
  omega

/-- **Existence of a transparent prime-order boson**: if `D ⊆ C` is a fusion subcategory of
Frobenius–Perron dimension `q ^ b` (`q` prime, `b ≥ 1`) with `Nat.Coprime q |U(C)|` and either
`q ≠ 2` or `b ≥ 2`, then `D` contains an invertible simple object `g ∈ C'` of order `q` with
`(β_ g g).hom = 𝟙 (g ⊗ g)`. -/
theorem exists_bosonic_transparent_prime_order
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (D : ObjectProperty C) [IsFusionSubcategory D]
    {q b : ℕ} (hq : Nat.Prime q) (hb : 1 ≤ b)
    (hdimD : let _ := fullSubcategoryRigidCategory D
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ D.FullSubcategory = ((q ^ b : ℕ) : ℝ))
    (hcop : Nat.Coprime q (Nat.card (universalGradingGroup C)))
    (hcase : q ≠ 2 ∨ 2 ≤ b) :
    ∃ g : InvertibleSimpleClasses.{w'} ℂ C,
      D g.1.repr ∧ orderOf g = q ∧
      (∀ Y : C, (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y)) ∧
      (β_ g.1.repr g.1.repr).hom = 𝟙 (g.1.repr ⊗ g.1.repr) := by
  classical
  let _ := fullSubcategoryRigidCategory D
  let _ := fullSubcategoryPivotalCategory D
  have hposD : ∀ X : D.FullSubcategory,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ D.FullSubcategory) :=
    fun X ↦ by
      apply ObjectProperty.hom_ext
      rw [leftDim_fullSubcategory D X, hpos X.obj, frobeniusPerronDim_fullSubcategory_eq D ℂ X]; rfl
  have hq_dvd_GD : q ∣ Nat.card (InvertibleSimpleClasses.{w'} ℂ D.FullSubcategory) :=
    prime_dvd_card_invertible_of_fpDim_prime_pow hposD hq hb hdimD
  let GD : Subgroup (InvertibleSimpleClasses.{w'} ℂ C) :=
    { carrier := { g | D g.1.repr }
      one_mem' := by
        rw [Set.mem_ofPred_eq, invertibleSimpleClasses_one_val ℂ]
        exact D.prop_of_iso (SimpleClasses.classOfReprIso (𝟙_ C)).symm D.prop_unit
      mul_mem' := fun {g h} hg hh ↦
        D.prop_of_iso (invertibleSimpleClassesMulReprIso ℂ g h).symm (D.prop_tensor hg hh)
      inv_mem' := fun {g} hg ↦ by
        exact D.prop_of_iso (SimpleClasses.dualReprIso g.1).symm
          (IsFusionSubcategory.rightDual hg) }
  let eGD : InvertibleSimpleClasses.{w'} ℂ D.FullSubcategory ≃ GD :=
    Equiv.ofBijective
      (fun g ↦ ⟨⟨(simpleClassesFullSubcategoryEquiv D g.1).1, by
          have _ : Simple g.1.repr.obj := (simple_iff_simple_obj g.1.repr).1 inferInstance
          change TauCeti.frobeniusPerronDim.{w'} ℂ (SimpleClasses.classOf g.1.repr.obj).repr = 1
          rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso g.1.repr.obj),
            ← frobeniusPerronDim_fullSubcategory_eq D ℂ g.1.repr]
          exact g.2⟩, (simpleClassesFullSubcategoryEquiv D g.1).2⟩)
      ⟨fun g₁ g₂ h ↦ by
          have hv : (simpleClassesFullSubcategoryEquiv D g₁.1).1 =
              (simpleClassesFullSubcategoryEquiv D g₂.1).1 :=
            Subtype.mk.inj (Subtype.mk.inj h)
          exact Subtype.ext <|
            (simpleClassesFullSubcategoryEquiv D).injective (Subtype.ext hv),
       fun ⟨⟨S, hS⟩, hDS⟩ ↦ by
        let T := (simpleClassesFullSubcategoryEquiv D).symm ⟨S, hDS⟩
        have _ : Simple T.repr.obj := (simple_iff_simple_obj T.repr).1 inferInstance
        have hTS : (simpleClassesFullSubcategoryEquiv D T).1 = S :=
          congrArg Subtype.val ((simpleClassesFullSubcategoryEquiv D).apply_symm_apply ⟨S, hDS⟩)
        have hTinv : IsInvertibleSimpleClass.{w'} ℂ T := by
          change TauCeti.frobeniusPerronDim.{w'} ℂ T.repr = 1
          rw [frobeniusPerronDim_fullSubcategory_eq D ℂ T.repr]
          have hcl : SimpleClasses.classOf T.repr.obj = S := hTS
          rw [← TauCeti.frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso T.repr.obj),
            hcl]
          exact hS
        exact ⟨⟨T, hTinv⟩, Subtype.ext (Subtype.ext hTS)⟩⟩
  have hcard_GD : Nat.card GD = Nat.card (InvertibleSimpleClasses.{w'} ℂ D.FullSubcategory) :=
    Nat.card_congr eGD.symm
  have hGD_dvd_q : Nat.card GD ∣ (q ^ b) ^ 2 := by
    let PD := pointedSubcatProp.{w'} ℂ D.FullSubcategory
    let _ := fullSubcategoryRigidCategory PD
    have hPD : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ PD.FullSubcategory =
        (Nat.card GD : ℝ) := by
      rw [hcard_GD]; exact frobeniusPerronGlobalDim_pointedSubcat ℂ
    exact frobeniusPerronGlobalDim_subcat_dvd_sq hposD hdimD PD hPD
  have htrans : ∀ g ∈ GD, ∀ Y : C,
      (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y) := by
    intro g hg Y
    have hpow : g ^ Nat.card GD = 1 := by
      let x : GD := ⟨g, hg⟩
      have hx : x ^ Nat.card GD = 1 := by
        let _ : Fintype GD := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      exact congrArg Subtype.val hx
    have hcop_GD : Nat.Coprime (Nat.card GD) (Nat.card (universalGradingGroup C)) := by
      have hpow_dvd : Nat.card GD ∣ q ^ (b * 2) := by rw [pow_mul]; exact hGD_dvd_q
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hpow_dvd
      rw [hk]; exact hcop.pow_left k
    exact braiding_comp_braiding_eq_id_of_coprime_order_grading g hpow hcop_GD Y
  obtain ⟨c, hc_eq, hc_sq⟩ := selfBraiding_homomorphism hpos GD htrans
  have hq_dvd : q ∣ Nat.card GD := by rwa [hcard_GD]
  have hodd_case : q ≠ 2 →
      ∃ g : InvertibleSimpleClasses.{w'} ℂ C,
        D g.1.repr ∧ orderOf g = q ∧
        (∀ Y : C, (β_ g.1.repr Y).hom ≫ (β_ Y g.1.repr).hom = 𝟙 (g.1.repr ⊗ Y)) ∧
        (β_ g.1.repr g.1.repr).hom = 𝟙 (g.1.repr ⊗ g.1.repr) := fun hq2 ↦ by
    let _ : Fact (Nat.Prime q) := ⟨hq⟩
    let _ : Fintype GD := Fintype.ofFinite _
    obtain ⟨g, hg_ord⟩ :=
      exists_prime_orderOf_dvd_card (G := GD) q (by rwa [← Nat.card_eq_fintype_card])
    have hc1 : c g = 1 := by
      have hq_pow : (c g) ^ q = 1 := by rw [← map_pow, ← hg_ord, pow_orderOf_eq_one, map_one]
      have h2_pow : (c g) ^ 2 = 1 := by rw [sq]; exact hc_sq g
      have hcop_q2 : Nat.Coprime q 2 := (Nat.Prime.coprime_iff_not_dvd hq).mpr fun h2 ↦
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      exact unit_eq_one_of_pow_eq_one_coprime hq_pow h2_pow hcop_q2
    refine ⟨g.1, g.2, ?_, htrans g.1 g.2, ?_⟩
    · rwa [← Subgroup.orderOf_mk]
    · rw [hc_eq g, hc1, Units.val_one, one_smul]
  rcases hcase with hq2 | hb2
  · exact hodd_case hq2
  · by_cases hq_eq : q = 2
    · subst hq_eq
      have h2_dvd_ker : 2 ∣ Nat.card c.ker :=
        two_dvd_card_ker_selfBraiding hpos D hb2 hdimD GD (fun g ↦ g.2) hcard_GD hGD_dvd_q hq_dvd
          htrans c hc_eq hc_sq
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let _ : Fintype c.ker := Fintype.ofFinite _
      obtain ⟨g, hg_ord⟩ :=
        exists_prime_orderOf_dvd_card (G := c.ker) 2 (by rwa [← Nat.card_eq_fintype_card])
      have hcg : c g.1 = 1 := g.2
      refine ⟨g.1.1, g.1.2, ?_, htrans g.1.1 g.1.2, ?_⟩
      · have h1 : orderOf g.1 = 2 := by rwa [← Subgroup.orderOf_mk]
        rwa [← Subgroup.orderOf_mk]
      · rw [hc_eq g.1, hcg, Units.val_one, one_smul]
    · exact hodd_case hq_eq

end InvertiblesAndBosons
end PaperLib.CategoryTheory
