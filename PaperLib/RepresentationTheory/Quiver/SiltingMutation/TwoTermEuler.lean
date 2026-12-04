/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import PaperLib.RepresentationTheory.SiltingMutation.TwoTerm
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import PaperLib.RepresentationTheory.Quiver.SiltingMutation.SerreDuality
import TauCeti.Algebra.Category.ModuleCat.Algebra

/-!
# Hom-Dimension Euler Formulas for Two-Term Homotopy Complexes

This module establishes finite-dimensionality propagation theorems and `ℤ`-valued Hom-dimension
Euler formulas for two-term complexes `HomotopyCategory.twoTerm` in the homotopy category `K(C)` of
a `K`-linear preadditive category `C` with a zero object over a field `K`:

1. **General four-term Euler formula and pretilting specializations**: assuming finite
   `K`-dimensionality only on the two diagonal spaces `T₀ ⟶ U₀` and `T₁ ⟶ U₁` together with shift
   orthogonality in degrees `+1` and `-1`, all three remaining spaces `T₀ ⟶ U₁`, `T₁ ⟶ U₀`, and
   `twoTerm dT ⟶ twoTerm dU` are automatically finite-dimensional over `K`, and their `K`-dimensions
   satisfy the exact alternating four-term identity in `ℤ`, specializing to pretilting binary
   biproducts and to endomorphism algebras under Hom-dimension symmetry.
2. **Degree-`0` single-complex Euler formula and presilting specialization**: assuming finite
   `K`-dimensionality of `T₀ ⟶ X` and degree-`1` shift vanishing against `X[0]`, both `T₁ ⟶ X` and
   `twoTerm dT ⟶ X[0]` are finite-dimensional over `K` with
   `dim_K Hom_{K(C)}(twoTerm dT, X[0]) = dim_K Hom_C(T₀, X) - dim_K Hom_C(T₁, X)`.
3. **Finite-dimensional and symmetric Frobenius `K`-algebra specializations**: concrete
   specializations on right `A`-modules `ModuleCat.{u} Aᵐᵒᵖ` over any finite-dimensional
   `K`-algebra `A` and diagonal endomorphism Euler formulas over symmetric Frobenius `K`-algebras.

## Main results

Inside `PaperLib.HomotopyCategory`:

* `finite_hom_twoTerm_neg`, `finite_hom_twoTerm_pos`, `finite_hom_twoTerm`: automatic
  `K`-finiteness of `T₀ ⟶ U₁`, `T₁ ⟶ U₀`, and `twoTerm dT ⟶ twoTerm dU` from diagonal
  Hom-finiteness and degree `±1` shift vanishing.
* `finrank_hom_twoTerm_eq`, `finrank_hom_twoTerm_eq_of_isPretilting_biprod`,
  `finrank_end_twoTerm_of_isPretilting`: general four-term `ℤ`-valued Euler formula, pretilting
  binary-biproduct specialization, and diagonal endomorphism specialization under Hom-dimension
  symmetry.
* `finite_hom_twoTerm_single_zero_pos`, `finite_hom_twoTerm_single_zero`,
  `finrank_hom_twoTerm_single_zero_eq`, `finrank_hom_twoTerm_single_zero_eq_of_isPresilting_biprod`:
  finiteness and two-term Euler formula against degree-`0` single complexes `X[0]`, plus its
  presilting binary-biproduct specialization.
* `finite_hom_twoTerm_moduleCat`, `finrank_hom_twoTerm_moduleCat_eq_of_isPretilting_biprod`,
  `finite_hom_twoTerm_single_zero_moduleCat_pos`, `finite_hom_twoTerm_single_zero_moduleCat`,
  `finrank_hom_twoTerm_single_zero_moduleCat_eq_of_isPresilting_biprod`,
  `finrank_end_twoTerm_of_isSymmetricFrobeniusFunctional_of_isPretilting`,
  `finrank_end_twoTerm_of_isSymmetricFrobeniusFunctional_of_isPresilting`: specializations to right
  `A`-modules `ModuleCat.{u} Aᵐᵒᵖ` over finite-dimensional and symmetric Frobenius `K`-algebras.

## References

* T. Adachi, O. Iyama, and I. Reiten, *τ-tilting theory* (2014), Compositio Math. 150, no. 3,
  415–452, doi:10.1112/S0010437X13007422.
* T. Aihara and O. Iyama, *Silting mutation in triangulated categories* (2012), J. Lond. Math. Soc.
  85, no. 3, 633–668, doi:10.1112/jlms/jdr055.
* D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional Algebras*
  (1988), London Math. Soc. Lecture Note Ser. 119, Cambridge Univ. Press.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Stud. Adv. Math. 38,
  Cambridge Univ. Press, doi:10.1017/CBO9781139644136, ISBN 0-521-43500-5.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated HomotopyCategory ZeroObject
open scoped ModuleCat

namespace PaperLib.HomotopyCategory

section ShiftVanishingCore

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

private lemma isZero_twoTerm_shift_X {P₁ P₀ : C} (d : P₁ ⟶ P₀) (n i : ℤ)
    (h1 : i + n ≠ -1) (h0 : i + n ≠ 0) :
    IsZero (((CochainComplex.twoTerm d)⟦n⟧).X i) :=
  (CochainComplex.isZero_twoTerm_X_of_ne d h1 h0).of_iso
    (eqToIso (CochainComplex.shiftFunctor_obj_X' (CochainComplex.twoTerm d) n i))

private lemma quotient_map_shift_eq_zero {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    {n : ℤ} (hn : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦n⟧, α = 0)
    (φ : CochainComplex.twoTerm dT ⟶ (CochainComplex.twoTerm dU)⟦n⟧) :
    Nonempty (Homotopy φ 0) := by
  let eDom : twoTerm dT ≅ (quotient C (.up ℤ)).obj (CochainComplex.twoTerm dT) :=
    eqToIso (twoTerm_def dT)
  let eShift : (twoTerm dU)⟦n⟧ ≅ (quotient C (.up ℤ)).obj ((CochainComplex.twoTerm dU)⟦n⟧) :=
    (shiftFunctor _ n).mapIso (eqToIso (twoTerm_def dU)) ≪≫
      (((quotient C (.up ℤ)).commShiftIso n).app (CochainComplex.twoTerm dU)).symm
  have hmap : (quotient C (.up ℤ)).map φ = 0 := by
    have hz := eDom.inv ≫= hn (eDom.hom ≫ (quotient C (.up ℤ)).map φ ≫ eShift.inv) =≫ eShift.hom
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      zero_comp, comp_zero] using hz
  exact (quotient_map_eq_zero_iff φ).mp hmap

private lemma eq_zero_of_hom_shift_neg_one_eq_zero {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (hneg : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧, α = 0)
    {h : T₀ ⟶ U₁} (hdT : dT ≫ h = 0) (hdU : h ≫ dU = 0) : h = 0 := by
  let CT := CochainComplex.twoTerm dT
  let CU := CochainComplex.twoTerm dU
  have hX0 : CT.X 0 = T₀ := CochainComplex.twoTerm_X_zero dT
  have hU0 : (CU⟦(-1 : ℤ)⟧).X 0 = U₁ :=
    (CochainComplex.shiftFunctor_obj_X' CU (-1) 0).trans (CochainComplex.twoTerm_X_neg_one dU)
  let φ : CT ⟶ CU⟦(-1 : ℤ)⟧ :=
    { f := fun i ↦ if hi : i = 0 then
        eqToHom ((congrArg CT.X hi).trans hX0) ≫ h ≫
          eqToHom ((congrArg (CU⟦(-1 : ℤ)⟧).X hi).trans hU0).symm
      else 0
      comm' := fun i j hij ↦ by
        have hj : i + 1 = j := hij
        by_cases hi1 : i = -1
        · subst hi1; obtain rfl : j = 0 := by omega
          have hne : ¬((-1 : ℤ) = 0) := by omega
          simp only [hne, dite_false, zero_comp, dite_true, CT,
            CochainComplex.twoTerm_d_neg_one_zero_eq, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← Category.assoc dT h, hdT, zero_comp, comp_zero]
        · by_cases hi0 : i = 0
          · subst hi0; obtain rfl : j = 1 := by omega
            have hne : ¬((1 : ℤ) = 0) := by omega
            simp only [dite_true, hne, dite_false, comp_zero, CU,
              CochainComplex.shiftFunctor_obj_d', Units.smul_def, Preadditive.comp_zsmul]
            have hdU' : CU.d (0 + -1) (1 + -1) =
                eqToHom ((congrArg CU.X (by omega : (0 : ℤ) + -1 = -1)).trans
                  (CochainComplex.twoTerm_X_neg_one dU)) ≫ dU ≫
                eqToHom ((congrArg CU.X (by omega : (1 : ℤ) + -1 = 0)).trans
                  (CochainComplex.twoTerm_X_zero dU)).symm :=
              CochainComplex.twoTerm_d_neg_one_zero_eq dU
            rw [hdU']
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            rw [← Category.assoc h dU, hdU, zero_comp, comp_zero, smul_zero]
          · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _ }
  obtain ⟨H⟩ := quotient_map_shift_eq_zero hneg φ
  have hc := H.comm 0
  have hz1 : CT.d 0 1 ≫ H.hom 1 0 = 0 :=
    (CochainComplex.isZero_twoTerm_X_of_ne dT (i := 1) (by omega) (by omega)).eq_of_tgt
      (CT.d 0 1) 0 ▸ zero_comp
  have hz2 : H.hom 0 (-1) ≫ (CU⟦(-1 : ℤ)⟧).d (-1) 0 = 0 :=
    (isZero_twoTerm_shift_X dU (-1) (-1) (by omega) (by omega)).eq_of_tgt
      (H.hom 0 (-1)) 0 ▸ zero_comp
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
    hz1, hz2, add_zero, zero_add] at hc
  have hc' := eqToHom hX0.symm ≫= hc =≫ eqToHom hU0
  simpa only [φ, dite_true, HomologicalComplex.zero_f_apply, zero_comp, comp_zero, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hc'

private lemma exists_sub_eq_of_hom_shift_one_eq_zero {T₁ T₀ U₁ U₀ : C}
    {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (hpos : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧, α = 0)
    (w : T₁ ⟶ U₀) : ∃ (f₁ : T₁ ⟶ U₁) (f₀ : T₀ ⟶ U₀), dT ≫ f₀ - f₁ ≫ dU = w := by
  let CT := CochainComplex.twoTerm dT
  let CU := CochainComplex.twoTerm dU
  have hT1 : CT.X (-1) = T₁ := CochainComplex.twoTerm_X_neg_one dT
  have hT0 : CT.X 0 = T₀ := CochainComplex.twoTerm_X_zero dT
  have hU0 : (CU⟦(1 : ℤ)⟧).X (-1) = U₀ :=
    (CochainComplex.shiftFunctor_obj_X' CU 1 (-1)).trans (CochainComplex.twoTerm_X_zero dU)
  have hU1 : (CU⟦(1 : ℤ)⟧).X (-2) = U₁ :=
    (CochainComplex.shiftFunctor_obj_X' CU 1 (-2)).trans (CochainComplex.twoTerm_X_neg_one dU)
  let γ : CT ⟶ CU⟦(1 : ℤ)⟧ :=
    { f := fun i ↦ if hi : i = -1 then
        eqToHom ((congrArg CT.X hi).trans hT1) ≫ w ≫
          eqToHom ((congrArg (CU⟦(1 : ℤ)⟧).X hi).trans hU0).symm
      else 0
      comm' := fun i j hij ↦ by
        have hj : i + 1 = j := hij
        by_cases hi1 : i = -1
        · subst hi1; obtain rfl : j = 0 := by omega
          exact (isZero_twoTerm_shift_X dU 1 0 (by omega) (by omega)).eq_of_tgt _ _
        · by_cases hi0 : i = 0
          · subst hi0; obtain rfl : j = 1 := by omega
            exact (isZero_twoTerm_shift_X dU 1 1 (by omega) (by omega)).eq_of_tgt _ _
          · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _ }
  obtain ⟨H⟩ := quotient_map_shift_eq_zero hpos γ
  let f₁ : T₁ ⟶ U₁ := eqToHom hT1.symm ≫ H.hom (-1) (-2) ≫ eqToHom hU1
  let f₀ : T₀ ⟶ U₀ := eqToHom hT0.symm ≫ H.hom 0 (-1) ≫ eqToHom hU0
  refine ⟨f₁, f₀, ?_⟩
  have hc0 := H.comm (-1)
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp),
    HomologicalComplex.zero_f_apply, add_zero] at hc0
  have hc := eqToHom hT1.symm ≫= hc0 =≫ eqToHom hU0
  have hγ : eqToHom hT1.symm ≫ γ.f (-1) ≫ eqToHom hU0 = w := by
    simp only [γ, dite_true, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hdT' : eqToHom hT1.symm ≫ (CT.d (-1) 0 ≫ H.hom 0 (-1)) ≫ eqToHom hU0 = dT ≫ f₀ := by
    simp only [CT, f₀, CochainComplex.twoTerm_d_neg_one_zero_eq, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hdU' : eqToHom hT1.symm ≫ (H.hom (-1) (-2) ≫ (CU⟦(1 : ℤ)⟧).d (-2) (-1)) ≫ eqToHom hU0 =
      -(f₁ ≫ dU) := by
    change eqToHom hT1.symm ≫ (H.hom (-1) (-2) ≫ ((1 : ℤ).negOnePow • CU.d (-1) 0)) ≫
      eqToHom hU0 = _
    rw [Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg, Preadditive.neg_comp,
      Preadditive.comp_neg]
    congr 1
    simp only [CU, f₁, CochainComplex.twoTerm_d_neg_one_zero_eq, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [Preadditive.add_comp, Preadditive.comp_add, hγ, hdT', hdU', ← sub_eq_add_neg] at hc
  exact hc.symm

private lemma hom_twoTerm_zero_shift_neg_one_eq_zero {T₁ T₀ : C} (dT : T₁ ⟶ T₀) (X : C)
    (α : twoTerm dT ⟶ (twoTerm (0 : (0 : C) ⟶ X))⟦(-1 : ℤ)⟧) : α = 0 := by
  let dX : (0 : C) ⟶ X := 0
  let eDom : twoTerm dT ≅ (quotient C (.up ℤ)).obj (CochainComplex.twoTerm dT) :=
    eqToIso (twoTerm_def dT)
  let eShift : (twoTerm dX)⟦(-1 : ℤ)⟧ ≅
      (quotient C (.up ℤ)).obj ((CochainComplex.twoTerm dX)⟦(-1 : ℤ)⟧) :=
    (shiftFunctor _ (-1 : ℤ)).mapIso (eqToIso (twoTerm_def dX)) ≪≫
      (((quotient C (.up ℤ)).commShiftIso (-1 : ℤ)).app (CochainComplex.twoTerm dX)).symm
  obtain ⟨ψ, hψ⟩ := (quotient C (.up ℤ)).map_surjective (eDom.inv ≫ α ≫ eShift.hom)
  have hψ0 : ψ = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
    by_cases hi1 : i = -1
    · subst hi1
      exact ((CochainComplex.isZero_twoTerm_zero_of_ne_zero X (i := -1 + -1) (by omega)).of_iso
        (eqToIso (CochainComplex.shiftFunctor_obj_X'
          (CochainComplex.twoTerm dX) (-1) (-1)))).eq_of_tgt _ _
    · by_cases hi0 : i = 0
      · subst hi0
        exact ((CochainComplex.isZero_twoTerm_zero_of_ne_zero X (i := 0 + -1) (by omega)).of_iso
          (eqToIso (CochainComplex.shiftFunctor_obj_X'
            (CochainComplex.twoTerm dX) (-1) 0))).eq_of_tgt _ _
      · exact (CochainComplex.isZero_twoTerm_X_of_ne dT hi1 hi0).eq_of_src _ _
  have hmid : eDom.inv ≫ α ≫ eShift.hom = 0 :=
    hψ.symm.trans ((congrArg (quotient C (.up ℤ)).map hψ0).trans
      ((quotient C (.up ℤ)).map_zero _ _))
  have hz := eDom.hom ≫= hmid =≫ eShift.inv
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    zero_comp, comp_zero] using hz

end ShiftVanishingCore

section FourTermEuler

variable (K : Type*) [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]

private noncomputable def deltaNegOne {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (T₀ ⟶ U₁) →ₗ[K] (T₁ ⟶ U₁) × (T₀ ⟶ U₀) :=
  (Linear.leftComp K U₁ dT).prod (Linear.rightComp K T₀ dU)

private noncomputable def deltaZero {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (T₁ ⟶ U₁) × (T₀ ⟶ U₀) →ₗ[K] (T₁ ⟶ U₀) :=
  (Linear.leftComp K U₀ dT).comp (LinearMap.snd K (T₁ ⟶ U₁) (T₀ ⟶ U₀)) -
    (Linear.rightComp K T₁ dU).comp (LinearMap.fst K (T₁ ⟶ U₁) (T₀ ⟶ U₀))

private lemma deltaZero_comp_deltaNegOne_apply {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    (h : T₀ ⟶ U₁) : deltaNegOne K dT dU h ∈ LinearMap.ker (deltaZero K dT dU) := by
  change dT ≫ (h ≫ dU) - (dT ≫ h) ≫ dU = 0
  rw [Category.assoc, sub_self]

private noncomputable def deltaNegOneToKer {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    (T₀ ⟶ U₁) →ₗ[K] LinearMap.ker (deltaZero K dT dU) :=
  (deltaNegOne K dT dU).codRestrict (LinearMap.ker (deltaZero K dT dU))
    (deltaZero_comp_deltaNegOne_apply K dT dU)

variable [HasZeroObject C]

private noncomputable def twoTermHomProj {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    LinearMap.ker (deltaZero K dT dU) →ₗ[K] (twoTerm dT ⟶ twoTerm dU) where
  toFun x := twoTermHom dT dU x.1.1 x.1.2 (sub_eq_zero.mp x.2)
  map_add' x y := (twoTermHom_add dT dU x.1.1 x.1.2 (sub_eq_zero.mp x.2)
    y.1.1 y.1.2 (sub_eq_zero.mp y.2)).symm
  map_smul' c x := (twoTermHom_smul dT dU c x.1.1 x.1.2 (sub_eq_zero.mp x.2)).symm

private lemma deltaNegOne_injective {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (hneg : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧, α = 0) :
    Function.Injective (deltaNegOne K dT dU) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  have hprod : (dT ≫ h, h ≫ dU) = (0, 0) := hh
  exact eq_zero_of_hom_shift_neg_one_eq_zero hneg (Prod.mk.inj hprod).1 (Prod.mk.inj hprod).2

private lemma deltaZero_surjective {T₁ T₀ U₁ U₀ : C} {dT : T₁ ⟶ T₀} {dU : U₁ ⟶ U₀}
    (hpos : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧, α = 0) :
    Function.Surjective (deltaZero K dT dU) := fun w ↦ by
  obtain ⟨f₁, f₀, hw⟩ := exists_sub_eq_of_hom_shift_one_eq_zero hpos w
  exact ⟨(f₁, f₀), hw⟩

private lemma twoTermHomProj_surjective {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    Function.Surjective (twoTermHomProj K dT dU) := fun φ ↦ by
  obtain ⟨f₁, f₀, hf, rfl⟩ := exists_twoTermHom φ
  exact ⟨⟨(f₁, f₀), sub_eq_zero.mpr hf⟩, rfl⟩

private lemma ker_twoTermHomProj_eq_range {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀) :
    LinearMap.ker (twoTermHomProj K dT dU) = LinearMap.range (deltaNegOneToKer K dT dU) := by
  ext x
  simp only [LinearMap.mem_ker, twoTermHomProj, LinearMap.coe_mk, AddHom.coe_mk,
    twoTermHom_eq_zero_iff, LinearMap.mem_range]
  refine ⟨fun ⟨h, h1, h0⟩ ↦ ⟨h, Subtype.ext (Prod.ext h1.symm h0.symm)⟩,
    fun ⟨h, hh⟩ ↦ ⟨h, ?_, ?_⟩⟩
  · exact (congrArg (fun z : LinearMap.ker (deltaZero K dT dU) ↦ z.1.1) hh).symm
  · exact (congrArg (fun z : LinearMap.ker (deltaZero K dT dU) ↦ z.1.2) hh).symm

/-- If `T₀ ⟶ U₀` and `T₁ ⟶ U₁` are finite-dimensional over `K` and every morphism
`twoTerm dT ⟶ (twoTerm dU)⟦-1⟧` vanishes in `K(C)`, then `T₀ ⟶ U₁` is finite-dimensional over
`K`. -/
theorem finite_hom_twoTerm_neg {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    [Module.Finite K (T₀ ⟶ U₀)] [Module.Finite K (T₁ ⟶ U₁)]
    (hneg : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧, α = 0) :
    Module.Finite K (T₀ ⟶ U₁) :=
  FiniteDimensional.of_injective (deltaNegOne K dT dU) (deltaNegOne_injective K hneg)

/-- If `T₀ ⟶ U₀` and `T₁ ⟶ U₁` are finite-dimensional over `K` and every morphism
`twoTerm dT ⟶ (twoTerm dU)⟦1⟧` vanishes in `K(C)`, then `T₁ ⟶ U₀` is finite-dimensional over
`K`. -/
theorem finite_hom_twoTerm_pos {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    [Module.Finite K (T₀ ⟶ U₀)] [Module.Finite K (T₁ ⟶ U₁)]
    (hpos : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧, α = 0) :
    Module.Finite K (T₁ ⟶ U₀) :=
  FiniteDimensional.of_surjective (deltaZero K dT dU) (deltaZero_surjective K hpos)

/-- If the diagonal morphism spaces `T₀ ⟶ U₀` and `T₁ ⟶ U₁` are finite-dimensional over `K`, then
the homotopy-category morphism space `twoTerm dT ⟶ twoTerm dU` is finite-dimensional over `K`. -/
theorem finite_hom_twoTerm {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    [Module.Finite K (T₀ ⟶ U₀)] [Module.Finite K (T₁ ⟶ U₁)] :
    Module.Finite K (twoTerm dT ⟶ twoTerm dU) :=
  FiniteDimensional.of_surjective (twoTermHomProj K dT dU) (twoTermHomProj_surjective K dT dU)

/-- General four-term `ℤ`-valued Hom-dimension Euler formula for two-term complexes in `K(C)`:
assuming `T₀ ⟶ U₀` and `T₁ ⟶ U₁` are finite-dimensional over `K` and shifted morphisms vanish in
degrees `+1` and `-1`, one has
`dim_K Hom_{K(C)}(twoTerm dT, twoTerm dU) = dim_K Hom_C(T₀, U₀) - dim_K Hom_C(T₁, U₀) -
dim_K Hom_C(T₀, U₁) + dim_K Hom_C(T₁, U₁)`. -/
theorem finrank_hom_twoTerm_eq {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    [Module.Finite K (T₀ ⟶ U₀)] [Module.Finite K (T₁ ⟶ U₁)]
    (hpos : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(1 : ℤ)⟧, α = 0)
    (hneg : ∀ α : twoTerm dT ⟶ (twoTerm dU)⟦(-1 : ℤ)⟧, α = 0) :
    (Module.finrank K (twoTerm dT ⟶ twoTerm dU) : ℤ) =
      (Module.finrank K (T₀ ⟶ U₀) : ℤ) - (Module.finrank K (T₁ ⟶ U₀) : ℤ) -
        (Module.finrank K (T₀ ⟶ U₁) : ℤ) + (Module.finrank K (T₁ ⟶ U₁) : ℤ) := by
  have : Module.Finite K (T₀ ⟶ U₁) := finite_hom_twoTerm_neg K dT dU hneg
  have : Module.Finite K (T₁ ⟶ U₀) := finite_hom_twoTerm_pos K dT dU hpos
  have : Module.Finite K (twoTerm dT ⟶ twoTerm dU) := finite_hom_twoTerm K dT dU
  have h1 := (deltaZero K dT dU).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (deltaZero_surjective K hpos), finrank_top,
    Module.finrank_prod] at h1
  have h2 := (twoTermHomProj K dT dU).finrank_range_add_finrank_ker
  have hinj : Function.Injective (deltaNegOneToKer K dT dU) := fun x y hxy ↦
    deltaNegOne_injective K hneg (congrArg Subtype.val hxy)
  rw [LinearMap.range_eq_top.mpr (twoTermHomProj_surjective K dT dU), finrank_top,
    ker_twoTermHomProj_eq_range, LinearMap.finrank_range_of_inj hinj] at h2
  omega

/-- Pretilting binary-biproduct specialization of the four-term Hom-dimension Euler formula: if
`twoTerm dT ⊞ twoTerm dU` is pretilting in `K(C)` and `T₀ ⟶ U₀` and `T₁ ⟶ U₁` are
finite-dimensional over `K`, then the four-term `ℤ`-valued Euler formula holds. -/
theorem finrank_hom_twoTerm_eq_of_isPretilting_biprod [HasBinaryBiproducts C]
    {T₁ T₀ U₁ U₀ : C} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    [Module.Finite K (T₀ ⟶ U₀)] [Module.Finite K (T₁ ⟶ U₁)]
    (h : IsPretilting (twoTerm dT ⊞ twoTerm dU)) :
    (Module.finrank K (twoTerm dT ⟶ twoTerm dU) : ℤ) =
      (Module.finrank K (T₀ ⟶ U₀) : ℤ) - (Module.finrank K (T₁ ⟶ U₀) : ℤ) -
        (Module.finrank K (T₀ ⟶ U₁) : ℤ) + (Module.finrank K (T₁ ⟶ U₁) : ℤ) := by
  have hTU := ((isPretilting_biprod_iff _ _).mp h).2.2.1
  exact finrank_hom_twoTerm_eq K dT dU (hTU 1 one_ne_zero) (hTU (-1) (by omega))

/-- Diagonal endomorphism specialization of the four-term Euler formula: if `twoTerm dT` is
pretilting in `K(C)`, `T₀ ⟶ T₀` and `T₁ ⟶ T₁` are finite-dimensional over `K`, and
`dim_K Hom_C(T₀, T₁) = dim_K Hom_C(T₁, T₀)`, then
`dim_K End_{K(C)}(twoTerm dT) = dim_K End_C(T₀) - 2 * dim_K Hom_C(T₁, T₀) + dim_K End_C(T₁)`. -/
theorem finrank_end_twoTerm_of_isPretilting {T₁ T₀ : C} (dT : T₁ ⟶ T₀)
    [Module.Finite K (T₀ ⟶ T₀)] [Module.Finite K (T₁ ⟶ T₁)]
    (hT : IsPretilting (twoTerm dT))
    (hsym : Module.finrank K (T₀ ⟶ T₁) = Module.finrank K (T₁ ⟶ T₀)) :
    (Module.finrank K (twoTerm dT ⟶ twoTerm dT) : ℤ) =
      (Module.finrank K (T₀ ⟶ T₀) : ℤ) - 2 * (Module.finrank K (T₁ ⟶ T₀) : ℤ) +
        (Module.finrank K (T₁ ⟶ T₁) : ℤ) := by
  have heq := finrank_hom_twoTerm_eq K dT dT (hT 1 one_ne_zero) (hT (-1) (by omega))
  rw [hsym] at heq
  omega

end FourTermEuler

section SingleZeroEuler

variable (K : Type*) [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]
  [HasZeroObject C]

private lemma hom_twoTerm_zero_shift_one_eq_zero_of_single {T₁ T₀ : C} {dT : T₁ ⟶ T₀} {X : C}
    (hpos : ∀ α : twoTerm dT ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧, α = 0)
    (α : twoTerm dT ⟶ (twoTerm (0 : (0 : C) ⟶ X))⟦(1 : ℤ)⟧) : α = 0 := by
  let e : (twoTerm (0 : (0 : C) ⟶ X))⟦(1 : ℤ)⟧ ≅ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧ :=
    (shiftFunctor _ (1 : ℤ)).mapIso (twoTermZeroIsoSingleZero X)
  have h1 : α ≫ e.hom = 0 := hpos (α ≫ e.hom)
  rw [← Category.comp_id α, ← e.hom_inv_id, ← Category.assoc, h1, zero_comp]

/-- If `T₀ ⟶ X` is finite-dimensional over `K` and every morphism
`twoTerm dT ⟶ ((singleFunctor C 0).obj X)⟦1⟧` vanishes in `K(C)`, then `T₁ ⟶ X` is
finite-dimensional over `K`. -/
theorem finite_hom_twoTerm_single_zero_pos {T₁ T₀ : C} (dT : T₁ ⟶ T₀) (X : C)
    [Module.Finite K (T₀ ⟶ X)]
    (hpos : ∀ α : twoTerm dT ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧, α = 0) :
    Module.Finite K (T₁ ⟶ X) := by
  have : Subsingleton (T₁ ⟶ (0 : C)) := ⟨fun f g ↦ (isZero_zero C).eq_of_tgt f g⟩
  exact finite_hom_twoTerm_pos K dT (0 : (0 : C) ⟶ X)
    (hom_twoTerm_zero_shift_one_eq_zero_of_single hpos)

/-- If `T₀ ⟶ X` is finite-dimensional over `K`, then `twoTerm dT ⟶ (singleFunctor C 0).obj X` is
finite-dimensional over `K`. -/
theorem finite_hom_twoTerm_single_zero {T₁ T₀ : C} (dT : T₁ ⟶ T₀) (X : C)
    [Module.Finite K (T₀ ⟶ X)] :
    Module.Finite K (twoTerm dT ⟶ (singleFunctor C 0).obj X) := by
  have : Subsingleton (T₁ ⟶ (0 : C)) := ⟨fun f g ↦ (isZero_zero C).eq_of_tgt f g⟩
  have : Module.Finite K (twoTerm dT ⟶ twoTerm (0 : (0 : C) ⟶ X)) :=
    finite_hom_twoTerm K dT (0 : (0 : C) ⟶ X)
  exact Module.Finite.equiv (Linear.homCongr K (Iso.refl _) (twoTermZeroIsoSingleZero X))

/-- Degree-`0` single-complex Hom-dimension Euler formula in `K(C)`: if `T₀ ⟶ X` is
finite-dimensional over `K` and `Hom_{K(C)}(twoTerm dT, X[0]⟦1⟧) = 0`, then
`dim_K Hom_{K(C)}(twoTerm dT, X[0]) = dim_K Hom_C(T₀, X) - dim_K Hom_C(T₁, X)`. -/
theorem finrank_hom_twoTerm_single_zero_eq {T₁ T₀ : C} (dT : T₁ ⟶ T₀) (X : C)
    [Module.Finite K (T₀ ⟶ X)]
    (hpos : ∀ α : twoTerm dT ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧, α = 0) :
    (Module.finrank K (twoTerm dT ⟶ (singleFunctor C 0).obj X) : ℤ) =
      (Module.finrank K (T₀ ⟶ X) : ℤ) - (Module.finrank K (T₁ ⟶ X) : ℤ) := by
  have : Subsingleton (T₁ ⟶ (0 : C)) := ⟨fun f g ↦ (isZero_zero C).eq_of_tgt f g⟩
  have : Subsingleton (T₀ ⟶ (0 : C)) := ⟨fun f g ↦ (isZero_zero C).eq_of_tgt f g⟩
  have heq := finrank_hom_twoTerm_eq K dT (0 : (0 : C) ⟶ X)
    (hom_twoTerm_zero_shift_one_eq_zero_of_single hpos)
    (hom_twoTerm_zero_shift_neg_one_eq_zero dT X)
  have hiso : Module.finrank K (twoTerm dT ⟶ twoTerm (0 : (0 : C) ⟶ X)) =
      Module.finrank K (twoTerm dT ⟶ (singleFunctor C 0).obj X) :=
    (Linear.homCongr K (Iso.refl _) (twoTermZeroIsoSingleZero X)).finrank_eq
  rw [hiso, Module.finrank_zero_of_subsingleton (M := T₀ ⟶ (0 : C)),
    Module.finrank_zero_of_subsingleton (M := T₁ ⟶ (0 : C))] at heq
  omega

/-- Presilting binary-biproduct specialization of the degree-`0` single-complex Euler formula: if
`twoTerm dT ⊞ (singleFunctor C 0).obj X` is presilting in `K(C)` and `T₀ ⟶ X` is
finite-dimensional over `K`, then
`dim_K Hom_{K(C)}(twoTerm dT, X[0]) = dim_K Hom_C(T₀, X) - dim_K Hom_C(T₁, X)`. -/
theorem finrank_hom_twoTerm_single_zero_eq_of_isPresilting_biprod [HasBinaryBiproducts C]
    {T₁ T₀ : C} (dT : T₁ ⟶ T₀) (X : C) [Module.Finite K (T₀ ⟶ X)]
    (h : IsPresilting (twoTerm dT ⊞ (singleFunctor C 0).obj X)) :
    (Module.finrank K (twoTerm dT ⟶ (singleFunctor C 0).obj X) : ℤ) =
      (Module.finrank K (T₀ ⟶ X) : ℤ) - (Module.finrank K (T₁ ⟶ X) : ℤ) :=
  finrank_hom_twoTerm_single_zero_eq K dT X
    (((isPresilting_biprod_iff _ _).mp h).2.2.1 1 Int.zero_lt_one)

end SingleZeroEuler

section FiniteDimensionalAlgebra

universe u

variable (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- Over a finite-dimensional `K`-algebra `A`, morphisms in `K(Mod-A)` between two-term complexes
of finitely generated right `A`-modules form a finite-dimensional `K`-vector space. -/
theorem finite_hom_twoTerm_moduleCat {T₁ T₀ U₁ U₀ : ModuleCat.{u} Aᵐᵒᵖ}
    (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    [Module.Finite Aᵐᵒᵖ T₁] [Module.Finite Aᵐᵒᵖ T₀]
    [Module.Finite Aᵐᵒᵖ U₁] [Module.Finite Aᵐᵒᵖ U₀] :
    Module.Finite K (twoTerm dT ⟶ twoTerm dU) := by
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact finite_hom_twoTerm K dT dU

/-- Over a finite-dimensional `K`-algebra `A`, if `T₁, T₀, U₁, U₀` are finitely generated right
`A`-modules and `twoTerm dT ⊞ twoTerm dU` is pretilting in `K(Mod-A)`, then the four-term
`ℤ`-valued Hom-dimension Euler formula holds. -/
theorem finrank_hom_twoTerm_moduleCat_eq_of_isPretilting_biprod
    {T₁ T₀ U₁ U₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀) (dU : U₁ ⟶ U₀)
    [Module.Finite Aᵐᵒᵖ T₁] [Module.Finite Aᵐᵒᵖ T₀]
    [Module.Finite Aᵐᵒᵖ U₁] [Module.Finite Aᵐᵒᵖ U₀]
    (h : IsPretilting (twoTerm dT ⊞ twoTerm dU)) :
    (Module.finrank K (twoTerm dT ⟶ twoTerm dU) : ℤ) =
      (Module.finrank K (T₀ ⟶ U₀) : ℤ) - (Module.finrank K (T₁ ⟶ U₀) : ℤ) -
        (Module.finrank K (T₀ ⟶ U₁) : ℤ) + (Module.finrank K (T₁ ⟶ U₁) : ℤ) := by
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact finrank_hom_twoTerm_eq_of_isPretilting_biprod K dT dU h

/-- Over a finite-dimensional `K`-algebra `A`, if `T₀` and `X` are finitely generated right
`A`-modules (without assuming `T₁` is finitely generated) and `twoTerm dT ⊞ X[0]` is presilting in
`K(Mod-A)`, then `T₁ ⟶ X` is finite-dimensional over `K`. -/
theorem finite_hom_twoTerm_single_zero_moduleCat_pos
    {T₁ T₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀) (X : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ T₀] [Module.Finite Aᵐᵒᵖ X]
    (h : IsPresilting (twoTerm dT ⊞ (singleFunctor (ModuleCat.{u} Aᵐᵒᵖ) 0).obj X)) :
    Module.Finite K (T₁ ⟶ X) := by
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact finite_hom_twoTerm_single_zero_pos K dT X
    (((isPresilting_biprod_iff _ _).mp h).2.2.1 1 Int.zero_lt_one)

/-- Over a finite-dimensional `K`-algebra `A`, if `T₀` and `X` are finitely generated right
`A`-modules (without assuming `T₁` is finitely generated), then `twoTerm dT ⟶ X[0]` is
finite-dimensional over `K`. -/
theorem finite_hom_twoTerm_single_zero_moduleCat
    {T₁ T₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀) (X : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ T₀] [Module.Finite Aᵐᵒᵖ X] :
    Module.Finite K (twoTerm dT ⟶ (singleFunctor (ModuleCat.{u} Aᵐᵒᵖ) 0).obj X) := by
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact finite_hom_twoTerm_single_zero K dT X

/-- Over a finite-dimensional `K`-algebra `A`, if `T₀` and `X` are finitely generated right
`A`-modules (without requiring `T₁` to be finitely generated over `A`) and `twoTerm dT ⊞ X[0]` is
presilting in `K(Mod-A)`, then
`dim_K Hom_{K(Mod-A)}(twoTerm dT, X[0]) = dim_K Hom_A(T₀, X) - dim_K Hom_A(T₁, X)`. -/
theorem finrank_hom_twoTerm_single_zero_moduleCat_eq_of_isPresilting_biprod
    {T₁ T₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀) (X : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ T₀] [Module.Finite Aᵐᵒᵖ X]
    (h : IsPresilting (twoTerm dT ⊞ (singleFunctor (ModuleCat.{u} Aᵐᵒᵖ) 0).obj X)) :
    (Module.finrank K (twoTerm dT ⟶ (singleFunctor (ModuleCat.{u} Aᵐᵒᵖ) 0).obj X) : ℤ) =
      (Module.finrank K (T₀ ⟶ X) : ℤ) - (Module.finrank K (T₁ ⟶ X) : ℤ) := by
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  exact finrank_hom_twoTerm_single_zero_eq_of_isPresilting_biprod K dT X h

/-- Over a finite-dimensional `K`-algebra `A` equipped with a symmetric Frobenius functional `φ`,
if `dT : T₁ ⟶ T₀` is a morphism of finitely generated right `A`-modules with `T₀` projective and
`twoTerm dT` is pretilting in `K(Mod-A)`, then
`dim_K End_{K(Mod-A)}(twoTerm dT) = dim_K End_A(T₀) - 2 * dim_K Hom_A(T₁, T₀) + dim_K End_A(T₁)`. -/
theorem finrank_end_twoTerm_of_isSymmetricFrobeniusFunctional_of_isPretilting
    {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
    {T₁ T₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀)
    [Module.Finite Aᵐᵒᵖ T₁] [Module.Finite Aᵐᵒᵖ T₀] [Module.Projective Aᵐᵒᵖ T₀]
    (hT : IsPretilting (twoTerm dT)) :
    (Module.finrank K (twoTerm dT ⟶ twoTerm dT) : ℤ) =
      (Module.finrank K (T₀ ⟶ T₀) : ℤ) - 2 * (Module.finrank K (T₁ ⟶ T₀) : ℤ) +
        (Module.finrank K (T₁ ⟶ T₁) : ℤ) := by
  have : FiniteDimensional K Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv K)
  have : Module.Finite K T₁ := LinearMap.finite_module_of_finite_op (K := K) T₁
  exact finrank_end_twoTerm_of_isPretilting K dT hT (hsym.finrank_modHom_symm T₀ T₁)

private lemma finite_twoTerm_X {T₁ T₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀)
    [Module.Finite Aᵐᵒᵖ T₁] [Module.Finite Aᵐᵒᵖ T₀] (i : ℤ) :
    Module.Finite Aᵐᵒᵖ ((CochainComplex.twoTerm dT).X i) := by
  by_cases h1 : i = -1
  · subst h1; rw [CochainComplex.twoTerm_X_neg_one]; infer_instance
  · by_cases h0 : i = 0
    · subst h0; rw [CochainComplex.twoTerm_X_zero]; infer_instance
    · rw [CochainComplex.twoTerm_X_of_ne dT h1 h0]
      have : Subsingleton (0 : ModuleCat.{u} Aᵐᵒᵖ) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      infer_instance

private lemma projective_twoTerm_X {T₁ T₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀)
    [Module.Projective Aᵐᵒᵖ T₁] [Module.Projective Aᵐᵒᵖ T₀] (i : ℤ) :
    Module.Projective Aᵐᵒᵖ ((CochainComplex.twoTerm dT).X i) := by
  by_cases h1 : i = -1
  · subst h1; rw [CochainComplex.twoTerm_X_neg_one]; infer_instance
  · by_cases h0 : i = 0
    · subst h0; rw [CochainComplex.twoTerm_X_zero]; infer_instance
    · rw [CochainComplex.twoTerm_X_of_ne dT h1 h0]
      have : Subsingleton (0 : ModuleCat.{u} Aᵐᵒᵖ) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      exact Module.Projective.of_equiv
        (LinearEquiv.ofSubsingleton (Fin 0 →₀ Aᵐᵒᵖ) (0 : ModuleCat.{u} Aᵐᵒᵖ))

/-- Over a finite-dimensional `K`-algebra `A` equipped with a symmetric Frobenius functional `φ`,
if `T₁` and `T₀` are finitely generated projective right `A`-modules and `twoTerm dT` is presilting
in `K(Mod-A)`, then
`dim_K End_{K(Mod-A)}(twoTerm dT) = dim_K End_A(T₀) - 2 * dim_K Hom_A(T₁, T₀) + dim_K End_A(T₁)`. -/
theorem finrank_end_twoTerm_of_isSymmetricFrobeniusFunctional_of_isPresilting
    {φ : A →ₗ[K] K} (hsym : φ.IsSymmetricFrobeniusFunctional)
    {T₁ T₀ : ModuleCat.{u} Aᵐᵒᵖ} (dT : T₁ ⟶ T₀)
    [Module.Finite Aᵐᵒᵖ T₁] [Module.Projective Aᵐᵒᵖ T₁]
    [Module.Finite Aᵐᵒᵖ T₀] [Module.Projective Aᵐᵒᵖ T₀]
    (hT : IsPresilting (twoTerm dT)) :
    (Module.finrank K (twoTerm dT ⟶ twoTerm dT) : ℤ) =
      (Module.finrank K (T₀ ⟶ T₀) : ℤ) - 2 * (Module.finrank K (T₁ ⟶ T₀) : ℤ) +
        (Module.finrank K (T₁ ⟶ T₁) : ℤ) := by
  have := finite_twoTerm_X dT
  have := projective_twoTerm_X dT
  have hPre : IsPretilting (twoTerm dT) := by
    rw [twoTerm_def] at hT ⊢
    exact (hsym.isPretilting_quotient_obj_iff_isPresilting (-1) 0
      (CochainComplex.twoTerm dT)).mpr hT
  exact finrank_end_twoTerm_of_isSymmetricFrobeniusFunctional_of_isPretilting K hsym dT hPre

end FiniteDimensionalAlgebra

end PaperLib.HomotopyCategory
