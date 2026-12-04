/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.CenterAdjunction
public import PaperLib.CategoryTheory.FusionCategory.ModularFactorization
public import PaperLib.CategoryTheory.FusionCategory.ModularQuantumDouble
public import PaperLib.CategoryTheory.FusionCategory.MugerCentralizer
public import PaperLib.CategoryTheory.FusionCategory.Subcategories
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory

import PaperLib.CategoryTheory.ModularTensorExtension.NondegenerateModularity
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.Analysis.RCLike.Sum
import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
import TauCeti.CategoryTheory.Monoidal.Center.Simple
import TauCeti.CategoryTheory.Monoidal.Pivotal.PseudoUnitary.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Semisimple.DualBasis
import TauCeti.CategoryTheory.Semisimple.Finrank

/-!
# Modularity, Frobenius–Perron Dimension, and Müger Centralizers of the Drinfeld Center

Let `C` be a complex fusion category and `Center C` its Drinfeld center. This module establishes
the fundamental global dimension, nondegeneracy, modularity, and Müger-centralizer character-sum
theorems for `Center C` under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Center.centerEmbedPosEssImage`: the essential image of the positive
  braided embedding `centerEmbedPos C : C ⥤ Center C` as an `ObjectProperty (Center C)`.
* `PaperLib.CategoryTheory.Center.centerEmbedPosSimpleClassesEquiv`: the canonical bijection
  between simple isomorphism classes of `C` and simple classes in `centerEmbedPosEssImage C`.

## Main results

* `PaperLib.CategoryTheory.Center.frobeniusPerronGlobalDim_center`,
  `PaperLib.CategoryTheory.Center.isWeaklyIntegral_center`: `FPdim (Center C) = FPdim C ^ 2` and
  weak integrality of `Center C`.
* `PaperLib.CategoryTheory.Center.nonempty_iso_unit_of_braiding_comp_braiding_eq_id`: triviality
  of the Müger center of `Center C` for any braided fusion category `C`.
* `PaperLib.CategoryTheory.Center.exists_modularFusionRing_center`: modularity of `Center C` when
  left categorical dimensions of `C` match Frobenius–Perron dimensions.
* `isFusionSubcategory_centerEmbedPosEssImage`,
  `frobeniusPerronGlobalDim_centerEmbedPosEssImage`,
  `frobeniusPerronGlobalDim_mugerCentralizerProp_centerEmbedPosEssImage`,
  `mugerCentralizerProp_mugerCentralizerProp_centerEmbedPosEssImage` (in
  `PaperLib.CategoryTheory.Center`): fusion subcategory structure, global Frobenius–Perron
  dimensions, and double Müger centralizer identity for `centerEmbedPosEssImage C`.
* `PaperLib.CategoryTheory.Center.sum_qdim_mul_conj_sMatrix_mugerCentralizer`: $S$-matrix
  character sum over the Müger centralizer of `centerEmbedPosEssImage C`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015][EGNO15] (ISBN 978-1-4704-2024-6).
* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
* [M. Müger, *From subfactors to categories and topology II: The quantum double of tensor
  categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219][Mug03]
  (DOI `10.1016/S0022-4049(02)00248-7`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.Center CategoryTheory.ExactPairing TauCeti

universe w' v u

namespace PaperLib.CategoryTheory.Center

/-! ### 1. Global Frobenius–Perron Dimension and Weak Integrality of `Center C` -/

section GlobalFPdim

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

/-- **Global Frobenius–Perron dimension of the Drinfeld center**: for any complex fusion category
`C` whose Drinfeld center is finite semisimple with finitely many simple classes and `w'`-small
skeleton, `FPdim (Center C) = FPdim C ^ 2`. -/
theorem frobeniusPerronGlobalDim_center
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [EssentiallySmall.{w'} (Center C)] :
    let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (Center C) =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C ^ 2 := by
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  dsimp only
  have hmult (Z : SimpleClasses (Center C)) (S : SimpleClasses C) :
      simpleMultiplicities Z.repr.1 S =
        simpleMultiplicities ((induction ℂ C).obj S.repr) Z := by
    calc simpleMultiplicities Z.repr.1 S
        = simpleMultiplicities Z.repr.1 (SimpleClasses.classOf S.repr) := by
          rw [SimpleClasses.classOf_repr]
      _ = Module.finrank ℂ (Z.repr.1 ⟶ S.repr) :=
          (TauCeti.finrank_homTo_simple_eq_simpleMultiplicities (k := ℂ) Z.repr.1 S.repr).symm
      _ = Module.finrank ℂ (Z.repr ⟶ (induction ℂ C).obj S.repr) :=
          (forgetInductionHomLinearEquiv ℂ Z.repr S.repr).finrank_eq.symm
      _ = simpleMultiplicities ((induction ℂ C).obj S.repr) (SimpleClasses.classOf Z.repr) :=
          TauCeti.finrank_hom_simple_eq_simpleMultiplicities (k := ℂ) Z.repr
            ((induction ℂ C).obj S.repr)
      _ = simpleMultiplicities ((induction ℂ C).obj S.repr) Z := by
          rw [SimpleClasses.classOf_repr]
  calc TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (Center C)
      = ∑ Z : SimpleClasses (Center C),
          TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr *
            TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr.1 := by
        rw [TauCeti.frobeniusPerronGlobalDim_def]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        rw [sq, frobeniusPerronDim_center_eq_forget ℂ Z.repr]
    _ = ∑ Z : SimpleClasses (Center C),
          ∑ S : SimpleClasses C,
            TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr *
              ((simpleMultiplicities Z.repr.1 S : ℝ) *
                TauCeti.frobeniusPerronDim.{w'} ℂ S.repr) := by
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        rw [TauCeti.frobeniusPerronDim_eq_sum.{w'} ℂ Z.repr.1, Finset.mul_sum]
    _ = ∑ S : SimpleClasses C,
          TauCeti.frobeniusPerronDim.{w'} ℂ S.repr *
            ∑ Z : SimpleClasses (Center C),
              (simpleMultiplicities ((induction ℂ C).obj S.repr) Z : ℝ) *
                TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        rw [hmult Z S]; ring
    _ = ∑ S : SimpleClasses C,
          TauCeti.frobeniusPerronDim.{w'} ℂ S.repr *
            (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C *
              TauCeti.frobeniusPerronDim.{w'} ℂ S.repr) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← TauCeti.frobeniusPerronDim_eq_sum.{w'} ℂ ((induction ℂ C).obj S.repr),
          frobeniusPerronDim_center_eq_forget ℂ ((induction ℂ C).obj S.repr),
          ← forget_obj, frobeniusPerronDim_forget_induction ℂ S.repr]
    _ = TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C *
          ∑ S : SimpleClasses C, TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
    _ = TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C ^ 2 := by
        rw [← TauCeti.frobeniusPerronGlobalDim_def, sq]

/-- If `C` is weakly integral, then its Drinfeld center `Center C` is weakly integral. -/
theorem isWeaklyIntegral_center
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [EssentiallySmall.{w'} (Center C)]
    (hWI : IsWeaklyIntegral.{w'} ℂ C) :
    let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
    IsWeaklyIntegral.{w'} ℂ (Center C) := by
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  obtain ⟨n, hn⟩ := hWI
  exact ⟨n ^ 2, by rw [frobeniusPerronGlobalDim_center, hn]; push_cast; ring⟩

end GlobalFPdim

/-! ### 2. Trivial Müger Center of `Center C` -/

section TrivialMugerHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]

private theorem inductionTerm_comp_homDual {A B Y : C}
    (g : Y ⊗ B ⟶ A) (f : A ⟶ Y ⊗ B) (h : Y ⊗ B ⟶ A) :
    inductionTerm ℂ (𝟙_ C) g f ≫ (α_ Y B (𝟙_ C ⊗ Bᘁ)).inv ≫ h ▷ (𝟙_ C ⊗ Bᘁ) =
      𝟙 _ ⊗≫ (f ≫ h) ▷ 𝟙_ C ▷ Aᘁ ▷ Y ⊗≫ A ◁ 𝟙_ C ◁ inductionMate ℂ Y g ⊗≫ 𝟙 _ := by
  rw [inductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (𝟙_ C ⊗ Aᘁ ⊗ Y) ⊗≫
          ((Y ⊗ B) ◁ (𝟙_ C ◁ inductionMate ℂ Y g) ≫ h ▷ (𝟙_ C ⊗ Bᘁ)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (𝟙_ C ⊗ Aᘁ ⊗ Y) ⊗≫
          (h ▷ (𝟙_ C ⊗ Aᘁ ⊗ Y) ≫ A ◁ (𝟙_ C ◁ inductionMate ℂ Y g)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

private theorem eq_zero_of_inductionMate_eq_zero {Y A B : C} {g : Y ⊗ B ⟶ A}
    (hm : inductionMate ℂ Y g = 0) : g = 0 := by
  have hev : (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ = 0 := by
    have h1 := inductionMate_whiskerRight_evaluation ℂ g
    rw [hm, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
    exact (cancel_epi (α_ Aᘁ Y B).hom).mp (by simpa [Category.assoc] using h1.symm)
  calc g = (λ_ (Y ⊗ B)).inv ≫ η_ A Aᘁ ▷ (Y ⊗ B) ≫ (α_ A Aᘁ (Y ⊗ B)).hom ≫
            A ◁ ((Aᘁ : C) ◁ g ≫ ε_ A Aᘁ) ≫ (ρ_ A).hom := by
          have hex : η_ A Aᘁ ▷ (Y ⊗ B) ≫ (A ⊗ Aᘁ) ◁ g = 𝟙_ C ◁ g ≫ η_ A Aᘁ ▷ A :=
            (whisker_exchange (η_ A Aᘁ) g).symm
          calc g = 𝟙 (Y ⊗ B) ⊗≫ 𝟙_ C ◁ g ⊗≫ (η_ A Aᘁ ▷ A ⊗≫ A ◁ ε_ A Aᘁ) ⊗≫ 𝟙 A := by
                  rw [ExactPairing.evaluation_coevaluation'']; monoidal
            _ = 𝟙 (Y ⊗ B) ⊗≫ (𝟙_ C ◁ g ≫ η_ A Aᘁ ▷ A) ⊗≫ A ◁ ε_ A Aᘁ ⊗≫ 𝟙 A := by monoidal
            _ = 𝟙 (Y ⊗ B) ⊗≫ (η_ A Aᘁ ▷ (Y ⊗ B) ≫ (A ⊗ Aᘁ) ◁ g) ⊗≫ A ◁ ε_ A Aᘁ ⊗≫ 𝟙 A := by
                  rw [hex]
            _ = _ := by monoidal
    _ = 0 := by rw [hev, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, comp_zero,
        comp_zero]

end TrivialMugerHelpers

section TrivialMugerCenter

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Finite (SimpleClasses C)] [Simple (𝟙_ C)]

attribute [local instance] Abelian.hasFiniteBiproducts

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  [RigidCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Finite (SimpleClasses C)] in
private theorem eq_zero_of_unitClass_whiskerLeft_eq_zero {A B : C} {φ : A ⟶ B}
    (hφ : ((SimpleClasses.classOf (𝟙_ C)).repr ◁ 𝟙_ C ◁ φ) = 0) : φ = 0 := by
  let T := SimpleClasses.classOf (𝟙_ C)
  let e : T.repr ⊗ 𝟙_ C ≅ 𝟙_ C := (ρ_ T.repr) ≪≫ SimpleClasses.classOfReprIso (𝟙_ C)
  have h1 : (T.repr ⊗ 𝟙_ C) ◁ φ = 0 := by
    calc (T.repr ⊗ 𝟙_ C) ◁ φ
        = (α_ T.repr (𝟙_ C) A).hom ≫ (T.repr ◁ 𝟙_ C ◁ φ) ≫ (α_ T.repr (𝟙_ C) B).inv := by
          monoidal
      _ = 0 := by rw [hφ, zero_comp, comp_zero]
  have h2 : 𝟙_ C ◁ φ = 0 := by
    calc 𝟙_ C ◁ φ
        = e.inv ▷ A ≫ e.hom ▷ A ≫ 𝟙_ C ◁ φ := by
          rw [← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp]
      _ = e.inv ▷ A ≫ (T.repr ⊗ 𝟙_ C) ◁ φ ≫ e.hom ▷ B := by rw [← whisker_exchange]
      _ = 0 := by rw [h1, zero_comp, comp_zero]
  calc φ = (λ_ A).inv ≫ (𝟙_ C ◁ φ) ≫ (λ_ B).hom := by monoidal
    _ = 0 := by rw [h2, zero_comp, comp_zero]

/-- **Trivial Müger center of the Drinfeld center**: for any complex braided fusion category `C`,
every simple object `Z : Center C` that double-braids trivially with all objects of `Center C` is
isomorphic to `𝟙_ (Center C)`. -/
theorem nonempty_iso_unit_of_braiding_comp_braiding_eq_id
    (Z : Center C) [Simple Z]
    (hZ : ∀ Y : Center C, (β_ Z Y).hom ≫ (β_ Y Z).hom = 𝟙 (Z ⊗ Y)) :
    Nonempty (Z ≅ 𝟙_ (Center C)) := by
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  have hβ (X : C) : (Z.2.β X).hom = (β_ X Z.1).inv := by
    have hY := congrArg Center.Hom.f (hZ ((centerEmbedPos C).obj X))
    change (Z.2.β X).hom ≫ (β_ X Z.1).hom = 𝟙 (Z.1 ⊗ X) at hY
    calc (Z.2.β X).hom = ((Z.2.β X).hom ≫ (β_ X Z.1).hom) ≫ (β_ X Z.1).inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (β_ X Z.1).inv := by rw [hY, Category.id_comp]
  have hind : inductionβHom ℂ (𝟙_ C) Z.1 = (β_ (inductionObj (𝟙_ C)) Z.1).hom := by
    have hY := congrArg Center.Hom.f (hZ ((induction ℂ C).obj (𝟙_ C)))
    simp only [Center.comp_f, Center.braiding_hom_f', Center.id_f, induction_obj,
      inductionCenterObj_fst, inductionCenterObj_snd, inductionHalfBraiding_β_hom] at hY
    change (Z.2.β (inductionObj (𝟙_ C))).hom ≫ inductionβHom ℂ (𝟙_ C) Z.1 =
      𝟙 (Z.1 ⊗ inductionObj (𝟙_ C)) at hY
    rw [hβ (inductionObj (𝟙_ C))] at hY
    calc inductionβHom ℂ (𝟙_ C) Z.1
        = (β_ (inductionObj (𝟙_ C)) Z.1).hom ≫
            ((β_ (inductionObj (𝟙_ C)) Z.1).inv ≫ inductionβHom ℂ (𝟙_ C) Z.1) := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = (β_ (inductionObj (𝟙_ C)) Z.1).hom := by rw [hY, Category.comp_id]
  let T := SimpleClasses.classOf (𝟙_ C)
  have hT_dual : T.dual = T := by
    change (SimpleClasses.classOf (𝟙_ C)).dual = SimpleClasses.classOf (𝟙_ C)
    rw [SimpleClasses.dual_classOf, SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨@rightDualIso C _ _ (𝟙_ C) _ (𝟙_ C)
      (RightRigidCategory.rightDual (𝟙_ C)).exact inferInstance⟩
  have hsub_unit_tensor (U : SimpleClasses C) (hUT : U ≠ T) :
      Subsingleton (𝟙_ C ⟶ Z.1 ⊗ U.repr) := by
    have hcomp : inductionβComponent ℂ (𝟙_ C) Z.1 T U = 0 := by
      rw [← ι_whiskerRight_inductionβHom_whiskerLeft_π ℂ (𝟙_ C) Z.1 T U, hind,
        braiding_naturality_left_assoc, ← whiskerLeft_comp, biproduct.ι_π_ne _ hUT.symm,
        MonoidalPreadditive.whiskerLeft_zero, comp_zero]
    let b := Module.finBasis ℂ (T.repr ⟶ Z.1 ⊗ U.repr)
    have hsum : ∑ k, inductionTerm ℂ (𝟙_ C) (b.homDual k) (b k) = 0 := by
      rw [← inductionβComponent_eq ℂ (𝟙_ C) Z.1 T U b, hcomp]
    have hempty : IsEmpty (Fin (Module.finrank ℂ (T.repr ⟶ Z.1 ⊗ U.repr))) := by
      refine ⟨fun k₀ ↦ ?_⟩
      have hpost := congrArg (· ≫ (α_ Z.1 U.repr (𝟙_ C ⊗ U.reprᘁ)).inv ≫
        b.homDual k₀ ▷ (𝟙_ C ⊗ U.reprᘁ)) hsum
      rw [zero_comp, Preadditive.sum_comp] at hpost
      have hterm (k : Fin (Module.finrank ℂ (T.repr ⟶ Z.1 ⊗ U.repr))) :
          inductionTerm ℂ (𝟙_ C) (b.homDual k) (b k) ≫ (α_ Z.1 U.repr (𝟙_ C ⊗ U.reprᘁ)).inv ≫
              b.homDual k₀ ▷ (𝟙_ C ⊗ U.reprᘁ) =
            if k = k₀ then
              𝟙 ((T.repr ⊗ 𝟙_ C ⊗ T.reprᘁ) ⊗ Z.1) ⊗≫
                T.repr ◁ 𝟙_ C ◁ inductionMate ℂ Z.1 (b.homDual k₀) ⊗≫
                𝟙 (T.repr ⊗ 𝟙_ C ⊗ U.reprᘁ)
            else 0 := by
        rw [inductionTerm_comp_homDual, b.apply_comp_homDual k k₀]
        split_ifs with hk
        · subst hk; monoidal
        · simp only [monoidalComp, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpost
      have hwh : T.repr ◁ 𝟙_ C ◁ inductionMate ℂ Z.1 (b.homDual k₀) = 0 := by
        have hiso :
            (T.repr ◁ (α_ (𝟙_ C) T.reprᘁ Z.1).inv) ≫
              (α_ T.repr (𝟙_ C ⊗ T.reprᘁ) Z.1).inv ≫
              (𝟙 ((T.repr ⊗ 𝟙_ C ⊗ T.reprᘁ) ⊗ Z.1) ⊗≫
                T.repr ◁ 𝟙_ C ◁ inductionMate ℂ Z.1 (b.homDual k₀) ⊗≫
                𝟙 (T.repr ⊗ 𝟙_ C ⊗ U.reprᘁ)) =
              T.repr ◁ 𝟙_ C ◁ inductionMate ℂ Z.1 (b.homDual k₀) := by monoidal
        rw [← hiso, hpost, comp_zero, comp_zero]
      have hmate0 : inductionMate ℂ Z.1 (b.homDual k₀) = 0 :=
        eq_zero_of_unitClass_whiskerLeft_eq_zero hwh
      exact b.homDual.ne_zero k₀ (eq_zero_of_inductionMate_eq_zero hmate0)
    have hfr0 : Module.finrank ℂ (T.repr ⟶ Z.1 ⊗ U.repr) = 0 :=
      Fintype.card_eq_zero_iff.mpr hempty |>.symm.trans (Fintype.card_fin _) |>.symm
    have hsubT : Subsingleton (T.repr ⟶ Z.1 ⊗ U.repr) :=
      Module.finrank_zero_iff.mp hfr0
    exact ⟨fun f g ↦ (cancel_epi (SimpleClasses.classOfReprIso (𝟙_ C)).hom).mp
      (Subsingleton.elim _ _)⟩
  have hsub_simple (S : SimpleClasses C) (hST : S ≠ T) : Subsingleton (S.repr ⟶ Z.1) := by
    have hSd : S.dual ≠ T := fun h ↦ hST <| by
      have h1 := congrArg SimpleClasses.dual h
      rwa [SimpleClasses.dual_dual, hT_dual] at h1
    have _ : Subsingleton (𝟙_ C ⟶ Z.1 ⊗ S.dual.repr) := hsub_unit_tensor S.dual hSd
    refine ⟨fun f g ↦ ?_⟩
    have h1 : tensorRightHomEquiv (𝟙_ C) S.repr S.reprᘁ Z.1 ((λ_ S.repr).hom ≫ f) ≫
          Z.1 ◁ (SimpleClasses.dualReprIso S).inv =
        tensorRightHomEquiv (𝟙_ C) S.repr S.reprᘁ Z.1 ((λ_ S.repr).hom ≫ g) ≫
          Z.1 ◁ (SimpleClasses.dualReprIso S).inv := Subsingleton.elim _ _
    have h2 := (cancel_mono (Z.1 ◁ (SimpleClasses.dualReprIso S).inv)).mp h1
    exact (cancel_epi (λ_ S.repr).hom).mp
      ((tensorRightHomEquiv (𝟙_ C) S.repr S.reprᘁ Z.1).injective h2)
  have hZ1_nz : ¬ IsZero Z.1 := fun hz ↦
    CategoryTheory.id_ne_zero Z (by apply Center.ext; exact hz.eq_of_src (𝟙 Z.1) 0)
  obtain ⟨ι, hι, g, hg, _, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Z.1
  let _ := hι; let _ := hg
  have hne_ι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hz0 : IsZero (⨁ g) :=
      ⟨fun X ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun i ↦ IsEmpty.elim h i⟩⟩,
       fun X ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun i ↦ IsEmpty.elim h i⟩⟩⟩
    exact hZ1_nz (IsZero.of_iso hz0 d)
  obtain ⟨i₀⟩ := hne_ι
  let S := SimpleClasses.classOf (g i₀)
  have hnz_S : (SimpleClasses.classOfReprIso (g i₀)).hom ≫ biproduct.ι g i₀ ≫ d.inv ≠ 0 := by
    intro h0
    have h1 : biproduct.ι g i₀ ≫ d.inv = 0 :=
      (cancel_epi (SimpleClasses.classOfReprIso (g i₀)).hom).mp (by simpa using h0)
    have h2 : 𝟙 (g i₀) = 0 := by
      calc 𝟙 (g i₀) = biproduct.ι g i₀ ≫ (d.inv ≫ d.hom) ≫ biproduct.π g i₀ := by
              rw [d.inv_hom_id, Category.id_comp, biproduct.ι_π_self]
        _ = (biproduct.ι g i₀ ≫ d.inv) ≫ d.hom ≫ biproduct.π g i₀ := by
              simp only [Category.assoc]
        _ = 0 := by rw [h1, zero_comp]
    exact CategoryTheory.id_ne_zero (g i₀) h2
  have hST : S = T := by
    by_contra hne
    have _ := hsub_simple S hne
    exact hnz_S (Subsingleton.elim _ 0)
  let e₀ : 𝟙_ C ≅ g i₀ :=
    (SimpleClasses.classOfReprIso (𝟙_ C)).symm ≪≫ eqToIso (congrArg SimpleClasses.repr hST.symm) ≪≫
      SimpleClasses.classOfReprIso (g i₀)
  let f : 𝟙_ C ⟶ Z.1 := e₀.hom ≫ biproduct.ι g i₀ ≫ d.inv
  have hf : f ≠ 0 := fun h0 ↦ hnz_S <| by
    have h1 : biproduct.ι g i₀ ≫ d.inv = 0 := (cancel_epi e₀.hom).mp (by simpa [f] using h0)
    rw [h1, comp_zero]
  let fZ : 𝟙_ (Center C) ⟶ Z :=
    { f := f
      comm := fun X ↦ by
        rw [hβ X, Center.tensorUnit_β]
        simp only [Iso.trans_hom, Iso.symm_hom]
        have hunit : (λ_ X).hom ≫ (ρ_ X).inv = (β_ X (𝟙_ C)).inv := by
          rw [← cancel_epi (β_ X (𝟙_ C)).hom, Iso.hom_inv_id, braiding_tensorUnit_right]
          simp
        rw [hunit]
        exact braiding_inv_naturality_left (C := C) f X }
  have hfZ : fZ ≠ 0 := fun h0 ↦ hf (congrArg Center.Hom.f h0)
  have _ : IsIso fZ := isIso_of_hom_simple hfZ
  exact ⟨(asIso fZ).symm⟩

end TrivialMugerCenter

/-! ### 3. Modularity of the Drinfeld Center -/

section CenterModularityHelpers

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

private theorem globalDim_ne_zero_of_hpos [Fintype (SimpleClasses C)]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    TauCeti.globalDim C ≠ 0 := by
  have _ : IsPseudoUnitary.{w'} C :=
    IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  exact globalDim_ne_zero_of_isPseudoUnitary.{w'}

private theorem leftDim_center_eq_fpDim [Finite (SimpleClasses C)]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [EssentiallySmall.{w'} (Center C)] (Z : Center C) :
    TauCeti.leftDim Z = (TauCeti.frobeniusPerronDim.{w'} ℂ Z : ℂ) • 𝟙 (𝟙_ (Center C)) := by
  apply Center.ext
  rw [Center.leftDim_f, hpos Z.1, ← frobeniusPerronDim_center_eq_forget ℂ Z]
  rfl

end CenterModularityHelpers

section CenterModularityMain

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

/-- **Modularity of the Drinfeld center**: for any complex braided pivotal fusion category `C`
whose left dimensions agree with Frobenius–Perron dimensions, `Center C` (equipped with its
canonical spherical ribbon structure) realizes a modular Verlinde fusion ring `M` of global
dimension `FPdim C ^ 2`. -/
theorem exists_modularFusionRing_center
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))] :
    let _ := TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
    let _ := Center.sphericalCategory (C := C)
    let _ := balancedOfBraidedPivotal (Center C)
    let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
    ∃ (n : ℕ) (M : ModularFusionRing (Fin (n + 1))),
      HasModularRealization M (Center C) ∧
      M.globalDim = TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C ^ 2 := by
  let _ := TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  let _ := Center.sphericalCategory (C := C)
  let _ := balancedOfBraidedPivotal (Center C)
  let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
  let _ : EssentiallySmall.{w'} (Center C) :=
    essentiallySmall_center_of_globalDim_ne_zero ℂ (globalDim_ne_zero_of_hpos hpos)
  dsimp only
  obtain ⟨n, M, hReal, hG⟩ :=
    exists_modularFusionRing_of_trivialMugerCenter (C := Center C)
      (leftDim_center_eq_fpDim hpos)
      (fun Z _ hZ ↦ nonempty_iso_unit_of_braiding_comp_braiding_eq_id Z hZ)
  refine ⟨n, M, hReal, hG.trans ?_⟩
  exact frobeniusPerronGlobalDim_center

end CenterModularityMain

/-! ### 4. Essential Image of `centerEmbedPos` and Its Double Müger Centralizer -/

section CenterEmbedPosSubcategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The essential image of the positive braided embedding `centerEmbedPos C : C ⥤ Center C` as
an `ObjectProperty (Center C)`. -/
def centerEmbedPosEssImage : ObjectProperty (Center C) :=
  (centerEmbedPos C).essImage

variable {C} in
/-- Membership characterization of `centerEmbedPosEssImage C`. -/
@[grind =]
theorem centerEmbedPosEssImage_iff (Z : Center C) :
    centerEmbedPosEssImage C Z ↔ ∃ X : C, Nonempty ((centerEmbedPos C).obj X ≅ Z) := by rfl

variable {C} in
/-- Every object in the strict image of `centerEmbedPos C` lies in `centerEmbedPosEssImage C`. -/
theorem centerEmbedPosEssImage_obj (X : C) :
    centerEmbedPosEssImage C ((centerEmbedPos C).obj X) :=
  ⟨X, ⟨Iso.refl _⟩⟩

variable {C} in
/-- The positive braided embedding `centerEmbedPos C` preserves simple objects. -/
theorem simple_centerEmbedPos_obj [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
    (X : C) [Simple X] :
    Simple ((centerEmbedPos C).obj X) := by
  have _ : Simple ((centerEmbedPos C).obj X).1 := inferInstanceAs (Simple X)
  exact Center.instSimple ((centerEmbedPos C).obj X)

end CenterEmbedPosSubcategory

section CenterEmbedPosFusion

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

private local instance instSimpleCenterEmbedPosObj (X : C) [Simple X] :
    Simple ((centerEmbedPos C).obj X) :=
  simple_centerEmbedPos_obj X

private theorem centerEmbedPosEssImage_eq_simpleSetObjProp
    [IsFiniteSemisimpleCategory (Center C)] :
    centerEmbedPosEssImage C =
      simpleSetObjProp { W : SimpleClasses (Center C) |
        ∃ S : SimpleClasses C, W = SimpleClasses.classOf ((centerEmbedPos C).obj S.repr) } := by
  classical
  ext Z
  refine ⟨fun ⟨X, ⟨e⟩⟩ W hW ↦ ?_, fun hZ ↦ ?_⟩
  · obtain ⟨ι, hι, f, hf, _, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι; let _ := hf
    let _ : HasFiniteBiproducts (Center C) := Abelian.hasFiniteBiproducts
    have _ : PreservesBiproduct f (centerEmbedPos C) :=
      preservesBiproduct_of_preservesProduct (centerEmbedPos C)
    let e' : Z ≅ ⨁ (fun i ↦ (centerEmbedPos C).obj (f i)) :=
      e.symm ≪≫ (centerEmbedPos C).mapIso d ≪≫ (centerEmbedPos C).mapBiproduct f
    rw [simpleMultiplicities_apply_eq_card _ e' W, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at hW
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp hW
    have hWi : SimpleClasses.classOf ((centerEmbedPos C).obj (f i)) = W :=
      (Finset.mem_filter.mp hi).2
    refine ⟨SimpleClasses.classOf (f i), hWi.symm.trans ?_⟩
    rw [SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨(centerEmbedPos C).mapIso (SimpleClasses.classOfReprIso (f i)).symm⟩
  · obtain ⟨ι, hι, g, hg, _, ⟨d⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Z
    let _ := hι; let _ := hg
    let _ : HasFiniteBiproducts (Center C) := Abelian.hasFiniteBiproducts
    have hmem (i : ι) : ∃ S : SimpleClasses C,
        SimpleClasses.classOf (g i) = SimpleClasses.classOf ((centerEmbedPos C).obj S.repr) := by
      refine hZ (SimpleClasses.classOf (g i)) ?_
      rw [simpleMultiplicities_apply_eq_card g d (SimpleClasses.classOf (g i)),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    choose S hS using hmem
    have hiso (i : ι) : Nonempty ((centerEmbedPos C).obj (S i).repr ≅ g i) :=
      (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp (hS i).symm
    let α (i : ι) : (centerEmbedPos C).obj (S i).repr ≅ g i := Classical.choice (hiso i)
    have _ : PreservesBiproduct (fun i ↦ (S i).repr) (centerEmbedPos C) :=
      preservesBiproduct_of_preservesProduct (centerEmbedPos C)
    exact ⟨⨁ (fun i ↦ (S i).repr),
      ⟨(centerEmbedPos C).mapBiproduct (fun i ↦ (S i).repr) ≪≫ biproduct.mapIso α ≪≫ d.symm⟩⟩

/-- The essential image of `centerEmbedPos C : C ⥤ Center C` is a fusion subcategory of
`Center C`. -/
theorem isFusionSubcategory_centerEmbedPosEssImage
    [Simple (𝟙_ C)] [IsFiniteSemisimpleCategory (Center C)] :
    IsFusionSubcategory (centerEmbedPosEssImage C) := by
  rw [centerEmbedPosEssImage_eq_simpleSetObjProp]
  rw [isFusionSubcategory_simpleSetObjProp_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleClasses.classOf (𝟙_ C), ?_⟩
    rw [SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨(Functor.Monoidal.εIso (centerEmbedPos C)) ≪≫
      (centerEmbedPos C).mapIso (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩
  · rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ U hU
    have he : ((SimpleClasses.classOf ((centerEmbedPos C).obj S₁.repr)).repr ⊗
        (SimpleClasses.classOf ((centerEmbedPos C).obj S₂.repr)).repr) ≅
        (centerEmbedPos C).obj (S₁.repr ⊗ S₂.repr) :=
      tensorIso (SimpleClasses.classOfReprIso _) (SimpleClasses.classOfReprIso _) ≪≫
        (Functor.Monoidal.μIso (centerEmbedPos C) S₁.repr S₂.repr)
    have hmem : centerEmbedPosEssImage C
        ((SimpleClasses.classOf ((centerEmbedPos C).obj S₁.repr)).repr ⊗
          (SimpleClasses.classOf ((centerEmbedPos C).obj S₂.repr)).repr) :=
      ⟨S₁.repr ⊗ S₂.repr, ⟨he.symm⟩⟩
    rw [centerEmbedPosEssImage_eq_simpleSetObjProp] at hmem
    exact hmem U hU
  · rintro _ ⟨S, rfl⟩
    refine ⟨S.dual, ?_⟩
    rw [SimpleClasses.dual_classOf, SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨((centerEmbedPos C).mapRightDualIso S.repr).symm ≪≫
      (centerEmbedPos C).mapIso (SimpleClasses.dualReprIso S).symm⟩

variable (C) in
/-- Canonical bijection between `SimpleClasses C` and the simple classes of `Center C` lying in
`centerEmbedPosEssImage C`. -/
def centerEmbedPosSimpleClassesEquiv
    [IsFiniteSemisimpleCategory (Center C)] :
    SimpleClasses C ≃ { Z : SimpleClasses (Center C) // centerEmbedPosEssImage C Z.repr } :=
  Equiv.ofBijective
    (fun S ↦ ⟨SimpleClasses.classOf ((centerEmbedPos C).obj S.repr),
      ⟨S.repr, ⟨(SimpleClasses.classOfReprIso ((centerEmbedPos C).obj S.repr)).symm⟩⟩⟩)
    ⟨fun S₁ S₂ h ↦ by
      have h' : SimpleClasses.classOf ((centerEmbedPos C).obj S₁.repr) =
          SimpleClasses.classOf ((centerEmbedPos C).obj S₂.repr) := congrArg Subtype.val h
      obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp h'
      exact (SimpleClasses.eq_iff_nonempty_iso S₁ S₂).mpr ⟨(Center.forget C).mapIso e⟩,
    fun ⟨Z, hZ⟩ ↦ by
      rw [centerEmbedPosEssImage_eq_simpleSetObjProp, simpleSetObjProp_repr_iff] at hZ
      obtain ⟨S, hS⟩ := hZ
      exact ⟨S, Subtype.ext hS.symm⟩⟩

/-- Evaluation of `centerEmbedPosSimpleClassesEquiv C` on a simple class `S : SimpleClasses C`. -/
@[simp]
theorem centerEmbedPosSimpleClassesEquiv_apply_val
    [IsFiniteSemisimpleCategory (Center C)] (S : SimpleClasses C) :
    (centerEmbedPosSimpleClassesEquiv C S).1 =
      let _ := simple_centerEmbedPos_obj S.repr
      SimpleClasses.classOf ((centerEmbedPos C).obj S.repr) := by rfl

/-- The fusion subcategory `centerEmbedPosEssImage C` of `Center C` has global Frobenius–Perron
dimension `FPdim C`. -/
theorem frobeniusPerronGlobalDim_centerEmbedPosEssImage
    [Linear ℂ C] [MonoidalLinear ℂ C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [Fintype (SimpleClasses C)] [EssentiallySmall.{w'} C]
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [EssentiallySmall.{w'} (Center C)] :
    let _ : IsFusionSubcategory (centerEmbedPosEssImage C) :=
      isFusionSubcategory_centerEmbedPosEssImage
    let _ := fullSubcategoryRigidCategory (centerEmbedPosEssImage C)
    let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (centerEmbedPosEssImage C).FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C := by
  classical
  let _ : IsFusionSubcategory (centerEmbedPosEssImage C) :=
    isFusionSubcategory_centerEmbedPosEssImage
  let _ := fullSubcategoryRigidCategory (centerEmbedPosEssImage C)
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  dsimp only
  rw [frobeniusPerronGlobalDim_fullSubcategory (centerEmbedPosEssImage C) ℂ]
  have hsub :
      ∑ S ∈ Finset.univ.filter (fun Z : SimpleClasses (Center C) ↦
          centerEmbedPosEssImage C Z.repr),
        TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2 =
      ∑ Z : { Z : SimpleClasses (Center C) // centerEmbedPosEssImage C Z.repr },
        TauCeti.frobeniusPerronDim.{w'} ℂ Z.1.repr ^ 2 :=
    Finset.sum_subtype (Finset.univ.filter fun Z : SimpleClasses (Center C) ↦
      centerEmbedPosEssImage C Z.repr) (p := fun Z ↦ centerEmbedPosEssImage C Z.repr)
      (fun _ ↦ by simp) (fun Z ↦ TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2)
  rw [hsub, ← Fintype.sum_equiv (centerEmbedPosSimpleClassesEquiv C)
      (fun S : SimpleClasses C ↦ TauCeti.frobeniusPerronDim.{w'} ℂ S.repr ^ 2) _ (fun S ↦ by
        simp only [centerEmbedPosSimpleClassesEquiv_apply_val]
        rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ
            (SimpleClasses.classOfReprIso ((centerEmbedPos C).obj S.repr)),
          frobeniusPerronDim_center_eq_forget ℂ ((centerEmbedPos C).obj S.repr),
          centerEmbedPos_obj_fst]),
    ← TauCeti.frobeniusPerronGlobalDim_def]

end CenterEmbedPosFusion

section DoubleCentralizer

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

private theorem frobeniusPerronGlobalDim_mul_mugerCentralizer_center
    [Fintype (SimpleClasses C)]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    (P : ObjectProperty (Center C)) [IsFusionSubcategory P] :
    let _ : (mugerCentralizerProp P).IsClosedUnderKernels := inferInstance
    let _ : (mugerCentralizerProp P).IsClosedUnderCokernels := inferInstance
    let _ := fullSubcategoryRigidCategory P
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
    let _ : EssentiallySmall.{w'} (Center C) :=
      essentiallySmall_center_of_globalDim_ne_zero ℂ (globalDim_ne_zero_of_hpos hpos)
    let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory *
        TauCeti.frobeniusPerronGlobalDim.{w'} ℂ (mugerCentralizerProp P).FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C ^ 2 := by
  let _ := TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  let _ := Center.sphericalCategory (C := C)
  let _ := balancedOfBraidedPivotal (Center C)
  let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
  let _ : EssentiallySmall.{w'} (Center C) :=
    essentiallySmall_center_of_globalDim_ne_zero ℂ (globalDim_ne_zero_of_hpos hpos)
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  let _ : (mugerCentralizerProp P).IsClosedUnderKernels := inferInstance
  let _ : (mugerCentralizerProp P).IsClosedUnderCokernels := inferInstance
  let _ := fullSubcategoryRigidCategory P
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp P)
  dsimp only
  obtain ⟨n, M, ⟨e, hR⟩, -⟩ := exists_modularFusionRing_center hpos
  have _ : IsModularCategory ℂ (Center C) := isModularCategory_of_isModularRealization hR
  have _ : IsPseudoUnitary.{w'} (Center C) :=
    IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim (fun Z _ ↦ leftDim_center_eq_fpDim hpos Z)
  exact (frobeniusPerronGlobalDim_mul_mugerCentralizer_eq.{w'} P).trans
    frobeniusPerronGlobalDim_center

/-- The Müger centralizer of `centerEmbedPosEssImage C` in `Center C` has global
Frobenius–Perron dimension `FPdim C`. -/
theorem frobeniusPerronGlobalDim_mugerCentralizerProp_centerEmbedPosEssImage
    [Fintype (SimpleClasses C)]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))] :
    let _ : (mugerCentralizerProp (centerEmbedPosEssImage C)).IsClosedUnderKernels := inferInstance
    let _ : (mugerCentralizerProp (centerEmbedPosEssImage C)).IsClosedUnderCokernels :=
      inferInstance
    let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (centerEmbedPosEssImage C))
    let _ : IsPseudoUnitary.{w'} C :=
      IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
    let _ : EssentiallySmall.{w'} (Center C) :=
      essentiallySmall_center_of_globalDim_ne_zero ℂ globalDim_ne_zero_of_isPseudoUnitary.{w'}
    let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
    TauCeti.frobeniusPerronGlobalDim.{w'} ℂ
        (mugerCentralizerProp (centerEmbedPosEssImage C)).FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C := by
  let _ : IsPseudoUnitary.{w'} C :=
    IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  let _ : EssentiallySmall.{w'} (Center C) :=
    essentiallySmall_center_of_globalDim_ne_zero ℂ globalDim_ne_zero_of_isPseudoUnitary.{w'}
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  let _ : IsFusionSubcategory (centerEmbedPosEssImage C) :=
    isFusionSubcategory_centerEmbedPosEssImage
  let _ : (mugerCentralizerProp (centerEmbedPosEssImage C)).IsClosedUnderKernels := inferInstance
  let _ : (mugerCentralizerProp (centerEmbedPosEssImage C)).IsClosedUnderCokernels := inferInstance
  let _ := fullSubcategoryRigidCategory (centerEmbedPosEssImage C)
  let _ := fullSubcategoryRigidCategory (mugerCentralizerProp (centerEmbedPosEssImage C))
  dsimp only
  have hmul := frobeniusPerronGlobalDim_mul_mugerCentralizer_center hpos (centerEmbedPosEssImage C)
  dsimp only at hmul
  rw [frobeniusPerronGlobalDim_centerEmbedPosEssImage, sq] at hmul
  have hD : (0 : ℝ) < TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C :=
    lt_of_lt_of_le zero_lt_one (TauCeti.one_le_frobeniusPerronGlobalDim.{w'} ℂ)
  exact mul_left_cancel₀ hD.ne' hmul

/-- **Double Müger centralizer theorem for `centerEmbedPosEssImage C`**: in the Drinfeld center of
a complex braided pivotal fusion category with `leftDim X = FPdim X • 𝟙 (𝟙_ C)`, taking the
Müger centralizer twice recovers `centerEmbedPosEssImage C`. -/
theorem mugerCentralizerProp_mugerCentralizerProp_centerEmbedPosEssImage
    [Finite (SimpleClasses C)]
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))] :
    mugerCentralizerProp (mugerCentralizerProp (centerEmbedPosEssImage C)) =
      centerEmbedPosEssImage C := by
  classical
  let _ : Fintype (SimpleClasses C) := Fintype.ofFinite _
  let _ : EssentiallySmall.{w'} (Center C) :=
    essentiallySmall_center_of_globalDim_ne_zero ℂ (globalDim_ne_zero_of_hpos hpos)
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  let P := centerEmbedPosEssImage C
  let P' := mugerCentralizerProp P
  let P'' := mugerCentralizerProp P'
  let _ : IsFusionSubcategory P := isFusionSubcategory_centerEmbedPosEssImage
  let _ : P'.IsClosedUnderKernels := inferInstance
  let _ : P'.IsClosedUnderCokernels := inferInstance
  let _ : P''.IsClosedUnderKernels := inferInstance
  let _ : P''.IsClosedUnderCokernels := inferInstance
  let _ := fullSubcategoryRigidCategory P
  let _ := fullSubcategoryRigidCategory P'
  let _ := fullSubcategoryRigidCategory P''
  have hFP_P : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C :=
    frobeniusPerronGlobalDim_centerEmbedPosEssImage
  have hFP_P' : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P'.FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C :=
    frobeniusPerronGlobalDim_mugerCentralizerProp_centerEmbedPosEssImage hpos
  have hmul' := frobeniusPerronGlobalDim_mul_mugerCentralizer_center hpos P'
  dsimp only at hmul'
  rw [hFP_P', sq] at hmul'
  have hD : (0 : ℝ) < TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C :=
    lt_of_lt_of_le zero_lt_one (TauCeti.one_le_frobeniusPerronGlobalDim.{w'} ℂ)
  have hFP_P'' : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P''.FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ P.FullSubcategory :=
    (mul_left_cancel₀ hD.ne' hmul').trans hFP_P.symm
  have hle : P ≤ P'' := fun X hX ↦
    (mugerCentralizerProp_iff P' X).mpr fun Y hY ↦
      (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding Y X).mp
        ((BraidedCategory.braidedCentralizes_comm X Y).mp
          ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding X Y).mpr
            ((mugerCentralizerProp_iff P Y).mp hY X hX)))
  let A := Finset.univ.filter fun Z : SimpleClasses (Center C) ↦ P Z.repr
  let B := Finset.univ.filter fun Z : SimpleClasses (Center C) ↦ P'' Z.repr
  have hAB : A ⊆ B := fun Z hZ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hle Z.repr (Finset.mem_filter.mp hZ).2⟩
  have hsum_eq : ∑ Z ∈ B, TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2 =
      ∑ Z ∈ A, TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2 := by
    rw [← frobeniusPerronGlobalDim_fullSubcategory P'' ℂ,
      ← frobeniusPerronGlobalDim_fullSubcategory P ℂ, hFP_P'']
  have hsdiff0 : ∑ Z ∈ B \ A, TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2 = 0 := by
    have hsplit := Finset.sum_sdiff hAB (f := fun Z : SimpleClasses (Center C) ↦
      TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2)
    linarith
  have hBA : B ⊆ A := fun Z hZ ↦ by
    by_contra hZA
    have hmem : Z ∈ B \ A := Finset.mem_sdiff.mpr ⟨hZ, hZA⟩
    have hposZ : 0 < TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2 :=
      pow_pos (TauCeti.frobeniusPerronDim_pos_of_simple.{w'} ℂ Z.repr) 2
    have hle_sum : TauCeti.frobeniusPerronDim.{w'} ℂ Z.repr ^ 2 ≤
        ∑ W ∈ B \ A, TauCeti.frobeniusPerronDim.{w'} ℂ W.repr ^ 2 :=
      Finset.single_le_sum
        (f := fun W : SimpleClasses (Center C) ↦ TauCeti.frobeniusPerronDim.{w'} ℂ W.repr ^ 2)
        (fun W _ ↦ sq_nonneg _) hmem
    linarith
  change P'' = P
  rw [IsFusionSubcategory.eq_simpleSetObjProp P'', IsFusionSubcategory.eq_simpleSetObjProp P]
  congr 1
  ext Z
  exact ⟨fun hZ ↦ (Finset.mem_filter.mp (hBA (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZ⟩))).2,
    fun hZ ↦ hle Z.repr hZ⟩

end DoubleCentralizer

/-! ### 5. Centralizer $S$-Matrix Character Sum -/

section CentralizerSMatrixSum

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
  [Fintype (SimpleClasses C)] [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

/-- **Centralizer $S$-matrix character sum**: for any modular realization
`IsModularRealization M (Center C) e` under the canonical spherical ribbon structure induced by
`hpos`, summing `M.qdim x * star (M.sMatrix y x)` over all simple objects `x` in the Müger
centralizer of `centerEmbedPosEssImage C` yields `FPdim C * M.qdim y` when `y` lies in
`centerEmbedPosEssImage C`, and `0` otherwise. -/
theorem sum_qdim_mul_conj_sMatrix_mugerCentralizer
    (hpos : ∀ X : C, TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w'} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    {n : ℕ} {M : ModularFusionRing (Fin (n + 1))} {e : Fin (n + 1) ≃ SimpleClasses (Center C)}
    (hR : let _ := TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
      let _ := Center.sphericalCategory (C := C)
      let _ := balancedOfBraidedPivotal (Center C)
      let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
      IsModularRealization M (Center C) e)
    [DecidablePred fun a : Fin (n + 1) ↦ centerEmbedPosEssImage C (e a).repr]
    [DecidablePred fun x : Fin (n + 1) ↦
      mugerCentralizerProp (centerEmbedPosEssImage C) (e x).repr]
    (y : Fin (n + 1)) :
    let J := Finset.univ.filter fun a : Fin (n + 1) ↦ centerEmbedPosEssImage C (e a).repr
    let K := Finset.univ.filter fun x : Fin (n + 1) ↦
      mugerCentralizerProp (centerEmbedPosEssImage C) (e x).repr
    ∑ x ∈ K, (M.qdim x : ℂ) * star (M.sMatrix y x) =
      if y ∈ J then (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) * (M.qdim y : ℂ) else 0 := by
  classical
  let _ := TauCeti.sphericalCategory_of_leftDim_eq_frobeniusPerronDim (fun X _ ↦ hpos X)
  let _ := Center.sphericalCategory (C := C)
  let B_pos := balancedOfBraidedPivotal (Center C)
  let _ := B_pos
  let _ := ribbonCategory_balancedOfBraidedPivotal_of_spherical (C := Center C)
  let _ : EssentiallySmall.{w'} (Center C) :=
    essentiallySmall_center_of_globalDim_ne_zero ℂ (globalDim_ne_zero_of_hpos hpos)
  let _ : Fintype (SimpleClasses (Center C)) := Fintype.ofFinite _
  let P := centerEmbedPosEssImage C
  let Q := mugerCentralizerProp P
  let _ : IsFusionSubcategory P := isFusionSubcategory_centerEmbedPosEssImage
  let _ : Q.IsClosedUnderKernels := inferInstance
  let _ : Q.IsClosedUnderCokernels := inferInstance
  let _ := fullSubcategoryRigidCategory Q
  let J := Finset.univ.filter fun a : Fin (n + 1) ↦ P (e a).repr
  let K := Finset.univ.filter fun x : Fin (n + 1) ↦ Q (e x).repr
  have hQ' : mugerCentralizerProp Q = P :=
    mugerCentralizerProp_mugerCentralizerProp_centerEmbedPosEssImage hpos
  have hFP_Q : TauCeti.frobeniusPerronGlobalDim.{w'} ℂ Q.FullSubcategory =
      TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C :=
    frobeniusPerronGlobalDim_mugerCentralizerProp_centerEmbedPosEssImage hpos
  have he_dual (i : Fin (n + 1)) : e (M.dual i) = (e i).dual := by
    have hf1 : M.fusion i (M.dual i) M.unit = 1 := by simpa using M.fusion_dual i (M.dual i)
    rw [← hR.map_fusion, hR.map_unit, ← SimpleClasses.classOf_repr (e (M.dual i)),
      ← fusionCoeff_eq_simpleMultiplicities ℂ, SimpleClasses.classOf_repr,
      fusionCoeff_classOf_unit] at hf1
    by_cases h : e i = (e (M.dual i)).dual
    · rw [h, SimpleClasses.dual_dual]
    · simp [h] at hf1
  have hK_dual {a : Fin (n + 1)} (ha : a ∈ K) : M.dual a ∈ K := by
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he_dual]
    exact Q.prop_of_iso (SimpleClasses.dualReprIso (e a)).symm
      (IsFusionSubcategory.rightDual ha.2)
  have hK_mul {a b k : Fin (n + 1)} (ha : a ∈ K) (hb : b ∈ K) (hk : M.fusion a b k ≠ 0) :
      k ∈ K := by
    rw [Finset.mem_filter] at ha hb ⊢
    have hmult : simpleMultiplicities ((e a).repr ⊗ (e b).repr) (e k) ≠ 0 := by
      rw [hR.map_fusion]; exact hk
    have hQten : Q ((e a).repr ⊗ (e b).repr) := Q.prop_tensor ha.2 hb.2
    rw [IsFusionSubcategory.eq_simpleSetObjProp Q] at hQten
    exact ⟨Finset.mem_univ _, hQten (e k) hmult⟩
  have hfusion_dual (a b k : Fin (n + 1)) : M.fusion a b k = M.fusion (M.dual a) k b := by
    rw [← hR.map_fusion, ← hR.map_fusion, he_dual, ← SimpleClasses.classOf_repr (e k),
      ← SimpleClasses.classOf_repr (e b), ← fusionCoeff_eq_simpleMultiplicities ℂ,
      ← fusionCoeff_eq_simpleMultiplicities ℂ, SimpleClasses.classOf_repr,
      SimpleClasses.classOf_repr, fusionCoeff_dual_left ℂ]
  have hqdim_eq (i : Fin (n + 1)) : M.qdim i = TauCeti.frobeniusPerronDim.{w'} ℂ (e i).repr :=
    Complex.ofReal_injective <| (hR.map_qdim i).symm.trans <|
      (endAlgEquivOfSimple_apply_eq_iff (k := ℂ) (End.of (quantumDim (e i).repr)) _).mpr <| by
        rw [quantumDim_eq_leftDim, leftDim_center_eq_fpDim hpos (e i).repr]
  have hFP_K : ∑ x ∈ K, M.qdim x ^ 2 = TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C := by
    rw [← hFP_Q, frobeniusPerronGlobalDim_fullSubcategory Q ℂ]
    simp_rw [K, Finset.sum_filter]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp [hqdim_eq a]
  let F (z : Fin (n + 1)) : ℂ := ∑ x ∈ K, (M.qdim x : ℂ) * M.sMatrix x z
  have hF_eig {a : Fin (n + 1)} (ha : a ∈ K) (z : Fin (n + 1)) :
      M.sMatrix a z * F z = (M.qdim a : ℂ) * (M.qdim z : ℂ) * F z := by
    calc M.sMatrix a z * F z
        = ∑ i ∈ K, (M.qdim i : ℂ) * (M.sMatrix a z * M.sMatrix i z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ K, (M.qdim i : ℂ) *
            ((M.qdim z : ℂ) * ∑ k ∈ K, (M.fusion a i k : ℂ) * M.sMatrix k z) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [M.verlinde_character_law a i z]
          refine congrArg ((M.qdim i : ℂ) * ·) (congrArg ((M.qdim z : ℂ) * ·)
            (Finset.sum_subset (Finset.subset_univ K) fun k _ hk ↦ ?_).symm)
          have h0 : M.fusion a i k = 0 := by_contra fun hnz ↦ hk (hK_mul ha hi hnz)
          simp [h0]
      _ = (M.qdim z : ℂ) * ∑ k ∈ K, M.sMatrix k z *
            ∑ i ∈ K, (M.fusion (M.dual a) k i : ℂ) * (M.qdim i : ℂ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hfusion_dual a i k]; ring
      _ = (M.qdim z : ℂ) * ∑ k ∈ K, M.sMatrix k z * ((M.qdim a : ℂ) * (M.qdim k : ℂ)) := by
          refine congrArg ((M.qdim z : ℂ) * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
          have hfull : ∑ i ∈ K, (M.fusion (M.dual a) k i : ℝ) * M.qdim i =
              ∑ i : Fin (n + 1), (M.fusion (M.dual a) k i : ℝ) * M.qdim i :=
            Finset.sum_subset (Finset.subset_univ K) fun i _ hi ↦ by
              have h0 : M.fusion (M.dual a) k i = 0 :=
                by_contra fun hnz ↦ hi (hK_mul (hK_dual ha) hk hnz)
              simp [h0]
          have hmulR : ∑ i ∈ K, (M.fusion (M.dual a) k i : ℝ) * M.qdim i =
              M.qdim a * M.qdim k := by rw [hfull, ← M.qdim_mul (M.dual a) k, M.qdim_dual]
          have hmulC : ∑ i ∈ K, (M.fusion (M.dual a) k i : ℂ) * (M.qdim i : ℂ) =
              (M.qdim a : ℂ) * (M.qdim k : ℂ) := by exact_mod_cast hmulR
          rw [hmulC]
      _ = (M.qdim a : ℂ) * (M.qdim z : ℂ) * F z := by
          simp_rw [F, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hF_mem (hy : F y ≠ 0) : y ∈ J := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hQ']
    have hs (a : Fin (n + 1)) (ha : a ∈ K) :
        M.sMatrix a y = (M.qdim a : ℂ) * (M.qdim y : ℂ) := mul_right_cancel₀ hy (hF_eig ha y)
    have hbr_simple {a : Fin (n + 1)} (ha : a ∈ K) :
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
    let R : ObjectProperty (Center C) := mugerCentralizerProp (fun Z ↦ Z = (e y).repr)
    suffices hRle : Q ≤ R from
      (mugerCentralizerProp_iff Q (e y).repr).mpr fun X hX ↦
        (BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mp
          ((BraidedCategory.braidedCentralizes_comm (e y).repr X).mp
            ((BraidedCategory.braidedCentralizes_iff_braiding_comp_braiding _ _).mpr
              ((mugerCentralizerProp_iff _ _).mp (hRle X hX) (e y).repr rfl)))
    rw [IsFusionSubcategory.eq_simpleSetObjProp Q, IsFusionSubcategory.eq_simpleSetObjProp R]
    intro X hX S hS
    let a := e.symm S
    have haK : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [a] using hX S hS⟩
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
                  (hbr_simple haK)))
          rw [hbr_comm, Category.id_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  have hF_eval : F y = if y ∈ J then
      (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) * (M.qdim y : ℂ) else 0 := by
    split_ifs with hyJ
    · have hQ'y : mugerCentralizerProp Q (e y).repr := by
        rw [hQ']; exact (Finset.mem_filter.mp hyJ).2
      have hms (x : Fin (n + 1)) (hx : x ∈ K) :
          M.sMatrix x y = (M.qdim x : ℂ) * (M.qdim y : ℂ) := by
        have hbr : (β_ (e x).repr (e y).repr).hom ≫ (β_ (e y).repr (e x).repr).hom =
            𝟙 ((e x).repr ⊗ (e y).repr) :=
          (mugerCentralizerProp_iff Q (e y).repr).mp hQ'y (e x).repr (Finset.mem_filter.mp hx).2
        have hqx : quantumDim (e x).repr = (M.qdim x : ℂ) • 𝟙 (𝟙_ (Center C)) :=
          (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (quantumDim (e x).repr))).symm.trans
            (by rw [hR.map_qdim x])
        have hqy : quantumDim (e y).repr = (M.qdim y : ℂ) • 𝟙 (𝟙_ (Center C)) :=
          (endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (quantumDim (e y).repr))).symm.trans
            (by rw [hR.map_qdim y])
        rw [← hR.map_sMatrix x y]
        refine (endAlgEquivOfSimple_apply_eq_iff (k := ℂ)
          (End.of (hopfLink (e x).repr (e y).repr)) _).mpr ?_
        rw [hopfLink_def, hbr, trace_id, quantumDim_tensor, hqx, hqy, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]
      calc F y = ∑ x ∈ K, (M.qdim x : ℂ) * ((M.qdim x : ℂ) * (M.qdim y : ℂ)) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [hms x hx]
        _ = ((∑ x ∈ K, M.qdim x ^ 2 : ℝ) : ℂ) * (M.qdim y : ℂ) := by
            rw [Complex.ofReal_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [Complex.ofReal_pow]; ring
        _ = (TauCeti.frobeniusPerronGlobalDim.{w'} ℂ C : ℂ) * (M.qdim y : ℂ) := by rw [hFP_K]
    · exact by_contra fun hne ↦ hyJ (hF_mem hne)
  have hstar := congrArg star hF_eval
  have hLHS : star (F y) = ∑ x ∈ K, (M.qdim x : ℂ) * star (M.sMatrix y x) := by
    simp only [F, star_sum, star_mul', RCLike.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [M.sMatrix_symm x y]
  rw [hLHS] at hstar
  refine hstar.trans ?_
  split_ifs <;> simp [RCLike.star_def]

end CentralizerSMatrixSum

end PaperLib.CategoryTheory.Center
