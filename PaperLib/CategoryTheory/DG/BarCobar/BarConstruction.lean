/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.DG.BarCobar.TwistingAdjunction

import PaperLib.Algebra.Bialgebra.Infinitesimal
import PaperLib.LinearAlgebra.TensorCoalgebra.Subcoalgebra
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Homology.AInfinity.Algebra
import TauCeti.Algebra.Homology.AInfinity.Algebra.CoaugmentedBar
import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar
import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar.TwistingCochain
import TauCeti.Algebra.Homology.AInfinity.Algebra.DG
import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Augmented
import TauCeti.Algebra.Homology.DG.Coalgebra.Cobar.TwistingCochain
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Extension
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.GradedCoderivation
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Grading
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Taylor
import TauCeti.LinearAlgebra.TensorCoalgebra.GradedCoderivation
import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Reduced Bar Construction and the Bar--Cobar Adjunction

This module constructs the reduced bar differential graded coalgebra
`B(A) = T^c(s \ker \varepsilon_A)` of an augmented differential graded algebra `(A, dA, eA)`
over any commutative ring `R`, proves the universal properties of both the cobar construction
`Ω C` and the bar construction `B(A)`, and establishes the fundamental Bar--Cobar adjunction
`Ω ⊣ B` together with its unit and counit, under standard Lean axioms.

## Main definitions

* `PaperLib.BarCobar.BarCarrier`, `PaperLib.BarCobar.barIdealGrading`,
  `PaperLib.BarCobar.barGrading`, `PaperLib.BarCobar.barDiff`: the reduced bar DG coalgebra
  `B(A)` on `TauCeti.TensorWords R eA.augmentationIdeal.toSubmodule`.
* `PaperLib.BarCobar.cobarNonAugUniversalEquiv`, `PaperLib.BarCobar.cobarUniversalEquiv`,
  `PaperLib.BarCobar.barUniversalEquiv`, `PaperLib.BarCobar.barCobarAdjunctionEquiv`: the
  universal equivalences and Bar--Cobar adjunction.
* `PaperLib.BarCobar.universalCobarTwisting`, `PaperLib.BarCobar.universalBarTwisting`,
  `PaperLib.BarCobar.barCobarUnit`, `PaperLib.BarCobar.barCobarCounit`: the universal twisting
  morphisms, unit `C → B(Ω C)`, and counit `Ω(B A) → A`.

## Main results

* `PaperLib.BarCobar.isConilpotentCoaugDGCoalgebra_bar`: `B(A)` is a conilpotent coaugmented
  differential graded coalgebra.
* `PaperLib.BarCobar.isAugmentedTwistingMorphism_universalCobarTwisting`,
  `PaperLib.BarCobar.isAugmentedTwistingMorphism_universalBarTwisting`: universal twisting
  morphisms for `Ω C` and `B(A)`.

## References

* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer (2012), Chapter 2 (Section 2.2), ISBN 978-3-642-30361-6.

## Tags

bar construction, cobar construction, bar-cobar adjunction, twisting morphism
-/

public section

noncomputable section

open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.BarCobar

universe uR uC uA

/-! ### 1. Reduced Bar DG Coalgebra `B(A)` -/

section BarConstruction

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} {hA : TauCeti.IsDGAlgebra 𝒜 dA}

/-- The carrier `T^c(s ker ε_A)` of the reduced bar construction of an augmented DG algebra. -/
abbrev BarCarrier (eA : TauCeti.DGAlgAugmentation hA) : Type (max uR uA) :=
  TauCeti.TensorWords R eA.augmentationIdeal.toSubmodule

private theorem isHomogeneous_augmentationIdeal (eA : TauCeti.DGAlgAugmentation hA) :
    DirectSum.SetLike.IsHomogeneous
      (TauCeti.InternalGrading.ofDecomposition 𝒜).piece eA.augmentationIdeal.toSubmodule :=
  (TauCeti.InternalGrading.isHomogeneous_ofDecomposition_piece_iff 𝒜
    eA.augmentationIdeal.toSubmodule).mpr eA.augmentationIdeal.is_homogeneous'

/-- The internal `ℤ`-grading on `eA.augmentationIdeal.toSubmodule` inherited from `𝒜`. -/
def barIdealGrading (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.InternalGrading R eA.augmentationIdeal.toSubmodule ℤ :=
  (TauCeti.InternalGrading.ofDecomposition 𝒜).submodule eA.augmentationIdeal.toSubmodule
    (isHomogeneous_augmentationIdeal eA)

@[simp] theorem barIdealGrading_piece (eA : TauCeti.DGAlgAugmentation hA) (p : ℤ) :
    (barIdealGrading eA).piece p = (𝒜 p).comap eA.augmentationIdeal.toSubmodule.subtype := by
  rw [barIdealGrading, TauCeti.InternalGrading.submodule_piece,
    TauCeti.InternalGrading.ofDecomposition_piece]
  rfl

/-- Membership in the degree-`p` piece of `ker ε_A` holds iff the underlying element lies in
`𝒜 p`. -/
theorem mem_barIdealGrading_piece (eA : TauCeti.DGAlgAugmentation hA) {p : ℤ}
    {x : eA.augmentationIdeal.toSubmodule} :
    x ∈ (barIdealGrading eA).piece p ↔ (x : A) ∈ 𝒜 p := by
  rw [barIdealGrading_piece]
  rfl

/-- Coercing the Koszul twist on `eA.augmentationIdeal.toSubmodule` back to `A` agrees with the
Koszul twist on `𝒜`. -/
@[simp] theorem coe_koszulTwist_barIdealGrading (eA : TauCeti.DGAlgAugmentation hA) (q : ℤ)
    (x : eA.augmentationIdeal.toSubmodule) :
    (((barIdealGrading eA).koszulTwist q x : eA.augmentationIdeal.toSubmodule) : A) =
      (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist q (x : A) := by
  have hsub : TauCeti.LinearMap.IsHomogeneous eA.augmentationIdeal.toSubmodule.subtype
      (barIdealGrading eA).piece (TauCeti.InternalGrading.ofDecomposition 𝒜).piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [add_zero, Submodule.coe_subtype,
        TauCeti.InternalGrading.ofDecomposition_piece] using
        (mem_barIdealGrading_piece eA).mp hx
  simpa using (hsub.koszulTwist_apply q x).symm

/-- The total cohomological grading on `BarCarrier eA`, where suspended letters `s a` sit in
degree `|a| - 1` (`shift 1`). -/
def barGrading (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.InternalGrading R (BarCarrier eA) ℤ :=
  TauCeti.TensorWords.grading ((barIdealGrading eA).shift 1)

@[simp] theorem barGrading_piece (eA : TauCeti.DGAlgAugmentation hA) (p : ℤ) :
    (barGrading eA).piece p =
      TauCeti.TensorWords.gradedPiece ((barIdealGrading eA).shift 1) p := by
  rw [barGrading, TauCeti.TensorWords.grading_piece]

private def augIdealEquiv (eA : TauCeti.DGAlgAugmentation hA) :
    eA.toAInfinityAugmentation.augmentationIdeal ≃ₗ[R] eA.augmentationIdeal.toSubmodule :=
  LinearEquiv.ofEq _ _ eA.toAInfinityAugmentation_augmentationIdeal

private theorem coe_augIdealEquiv (eA : TauCeti.DGAlgAugmentation hA)
    (x : eA.toAInfinityAugmentation.augmentationIdeal) :
    ((augIdealEquiv eA x : eA.augmentationIdeal.toSubmodule) : A) = (x : A) :=
  rfl

private theorem coe_augIdealEquiv_symm (eA : TauCeti.DGAlgAugmentation hA)
    (x : eA.augmentationIdeal.toSubmodule) :
    (((augIdealEquiv eA).symm x : eA.toAInfinityAugmentation.augmentationIdeal) : A) = (x : A) :=
  rfl

private theorem isHomogeneous_augIdealEquiv (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.LinearMap.IsHomogeneous (augIdealEquiv eA).toLinearMap
      eA.toAInfinityAugmentation.reducedAlgebra.grading.piece (barIdealGrading eA).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero, mem_barIdealGrading_piece]
  change ((augIdealEquiv eA x : eA.augmentationIdeal.toSubmodule) : A) ∈ 𝒜 p
  rw [coe_augIdealEquiv]
  rw [TauCeti.AInfinityAlgebra.Augmentation.reducedAlgebra_grading,
    TauCeti.AInfinityAlgebra.Augmentation.reducedGrading_piece, Submodule.mem_comap,
    Submodule.subtype_apply, TauCeti.IsNonUnitalDGAlgebra.toAInfinityAlgebra_grading,
    TauCeti.InternalGrading.ofDecomposition_piece] at hx
  exact hx

private theorem isHomogeneous_augIdealEquiv_symm (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.LinearMap.IsHomogeneous (augIdealEquiv eA).symm.toLinearMap
      (barIdealGrading eA).piece eA.toAInfinityAugmentation.reducedAlgebra.grading.piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero, TauCeti.AInfinityAlgebra.Augmentation.reducedAlgebra_grading,
    TauCeti.AInfinityAlgebra.Augmentation.reducedGrading_piece, Submodule.mem_comap,
    Submodule.subtype_apply, TauCeti.IsNonUnitalDGAlgebra.toAInfinityAlgebra_grading,
    TauCeti.InternalGrading.ofDecomposition_piece]
  change (((augIdealEquiv eA).symm x : eA.toAInfinityAugmentation.augmentationIdeal) : A) ∈ 𝒜 p
  rw [coe_augIdealEquiv_symm]
  exact (mem_barIdealGrading_piece eA).mp (by simpa only [add_zero] using hx)

private def barWordsEquiv (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.TensorWords R eA.toAInfinityAugmentation.augmentationIdeal ≃ₗc[R] BarCarrier eA :=
  TauCeti.TensorWords.mapCoalgEquiv (augIdealEquiv eA)

/-- The reduced bar differential on `BarCarrier eA`, transporting
`eA.toAInfinityAugmentation.reducedAlgebra.coaugmentedBarDifferential` to `BarCarrier eA`. -/
def barDiff (eA : TauCeti.DGAlgAugmentation hA) : BarCarrier eA →ₗ[R] BarCarrier eA :=
  (barWordsEquiv eA).toLinearMap ∘ₗ
    eA.toAInfinityAugmentation.reducedAlgebra.coaugmentedBarDifferential ∘ₗ
    (barWordsEquiv eA).symm.toLinearMap

@[simp] theorem barDiff_one (eA : TauCeti.DGAlgAugmentation hA) :
    barDiff eA (1 : BarCarrier eA) = 0 := by
  have h1 : (barWordsEquiv eA).symm.toLinearMap (1 : BarCarrier eA) = 1 := by
    change (barWordsEquiv eA).symm 1 = 1
    rw [barWordsEquiv, TauCeti.TensorWords.mapCoalgEquiv_symm_apply, TauCeti.TensorWords.map_one]
  rw [barDiff, LinearMap.comp_apply, LinearMap.comp_apply, h1,
    TauCeti.AInfinityAlgebra.coaugmentedBarDifferential_one, map_zero]

@[simp] theorem barDiff_sq (eA : TauCeti.DGAlgAugmentation hA) :
    barDiff eA ∘ₗ barDiff eA = 0 := by
  let E := (barWordsEquiv eA).toLinearMap
  let E_inv := (barWordsEquiv eA).symm.toLinearMap
  let b := eA.toAInfinityAugmentation.reducedAlgebra.coaugmentedBarDifferential
  have hcancel : E_inv ∘ₗ E = LinearMap.id :=
    LinearMap.ext fun w ↦ (barWordsEquiv eA).symm_apply_apply w
  change (E ∘ₗ b ∘ₗ E_inv) ∘ₗ (E ∘ₗ b ∘ₗ E_inv) = 0
  calc
    (E ∘ₗ b ∘ₗ E_inv) ∘ₗ (E ∘ₗ b ∘ₗ E_inv)
        = E ∘ₗ b ∘ₗ (E_inv ∘ₗ E) ∘ₗ b ∘ₗ E_inv := by
          simp only [LinearMap.comp_assoc]
    _ = E ∘ₗ (b ∘ₗ b) ∘ₗ E_inv := by
          rw [hcancel, LinearMap.id_comp, LinearMap.comp_assoc]
    _ = 0 := by
          rw [TauCeti.AInfinityAlgebra.coaugmentedBarDifferential_sq, LinearMap.zero_comp,
            LinearMap.comp_zero]

/-- The reduced bar differential is homogeneous of degree `1` for `barGrading eA`. -/
theorem isHomogeneous_barDiff (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.LinearMap.IsHomogeneous (barDiff eA) (barGrading eA).piece (barGrading eA).piece 1 := by
  let G' := eA.toAInfinityAugmentation.reducedAlgebra.grading
  have h1 : TauCeti.LinearMap.IsHomogeneous (barWordsEquiv eA).symm.toLinearMap
      (barGrading eA).piece (TauCeti.TensorWords.gradedPiece (G'.shift 1)) 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro D z hz
    rw [add_zero]
    rw [barGrading_piece] at hz
    have hmap : (barWordsEquiv eA).symm.toLinearMap z =
        TauCeti.TensorWords.map (augIdealEquiv eA).symm.toLinearMap z := by
      change (barWordsEquiv eA).symm z = _
      rw [barWordsEquiv, TauCeti.TensorWords.mapCoalgEquiv_symm_apply]
    rw [hmap]
    refine TauCeti.TensorWords.gradedPiece_induction (motive := fun w ↦
      TauCeti.TensorWords.map (augIdealEquiv eA).symm.toLinearMap w ∈
        TauCeti.TensorWords.gradedPiece (G'.shift 1) D) hz ?_ (by simp) ?_ ?_
    · intro n d x hx hd
      rw [TauCeti.TensorWords.map_of_tprod, ← hd]
      refine TauCeti.TensorWords.mem_gradedPiece_of_tprod _ _ d fun i ↦ ?_
      rw [TauCeti.InternalGrading.shift_piece]
      have hxi := hx i
      rw [TauCeti.InternalGrading.shift_piece] at hxi
      simpa only [add_zero] using (isHomogeneous_augIdealEquiv_symm eA).map_mem hxi
    · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu
  have h2 := eA.toAInfinityAugmentation.reducedAlgebra.isHomogeneous_coaugmentedBarDifferential
  have h3 : TauCeti.LinearMap.IsHomogeneous (barWordsEquiv eA).toLinearMap
      (TauCeti.TensorWords.gradedPiece (G'.shift 1)) (barGrading eA).piece 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro D z hz
    rw [add_zero, barGrading_piece]
    have hmap : (barWordsEquiv eA).toLinearMap z =
        TauCeti.TensorWords.map (augIdealEquiv eA).toLinearMap z := by
      change barWordsEquiv eA z = _
      rw [barWordsEquiv, TauCeti.TensorWords.mapCoalgEquiv_apply]
    rw [hmap]
    refine TauCeti.TensorWords.gradedPiece_induction (motive := fun w ↦
      TauCeti.TensorWords.map (augIdealEquiv eA).toLinearMap w ∈
        TauCeti.TensorWords.gradedPiece ((barIdealGrading eA).shift 1) D) hz ?_ (by simp) ?_ ?_
    · intro n d x hx hd
      rw [TauCeti.TensorWords.map_of_tprod, ← hd]
      refine TauCeti.TensorWords.mem_gradedPiece_of_tprod _ _ d fun i ↦ ?_
      rw [TauCeti.InternalGrading.shift_piece]
      have hxi := hx i
      rw [TauCeti.InternalGrading.shift_piece] at hxi
      simpa only [add_zero] using (isHomogeneous_augIdealEquiv eA).map_mem hxi
    · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu
  have hc := h3.comp (h2.comp h1)
  rw [zero_add, add_zero] at hc
  exact hc

/-- The reduced bar differential is a degree-`1` graded coderivation on `BarCarrier eA`. -/
theorem isGradedCoderivation_barDiff (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.TensorWords.IsGradedCoderivation ((barIdealGrading eA).shift 1) 1 (barDiff eA) := by
  let G' := eA.toAInfinityAugmentation.reducedAlgebra.grading
  let E := (barWordsEquiv eA).toLinearMap
  let E_inv := (barWordsEquiv eA).symm.toLinearMap
  have hE : E = TauCeti.TensorWords.map (augIdealEquiv eA).toLinearMap := LinearMap.ext fun z ↦
    TauCeti.TensorWords.mapCoalgEquiv_apply (augIdealEquiv eA) z
  have hEinv : E_inv = TauCeti.TensorWords.map (augIdealEquiv eA).symm.toLinearMap :=
    LinearMap.ext fun z ↦ TauCeti.TensorWords.mapCoalgEquiv_symm_apply (augIdealEquiv eA) z
  have h_E_inv : E ∘ₗ E_inv = LinearMap.id :=
    LinearMap.ext fun w ↦ (barWordsEquiv eA).apply_symm_apply w
  have hΔE : TauCeti.TensorWords.deconcatenation R _ ∘ₗ E =
      TensorProduct.map E E ∘ₗ TauCeti.TensorWords.deconcatenation R _ := by
    rw [hE, TauCeti.TensorWords.deconcatenation_natural]
  have hΔEinv : TauCeti.TensorWords.deconcatenation R _ ∘ₗ E_inv =
      TensorProduct.map E_inv E_inv ∘ₗ TauCeti.TensorWords.deconcatenation R _ := by
    rw [hEinv, TauCeti.TensorWords.deconcatenation_natural]
  have hkt : TauCeti.TensorWords.map ((G'.shift 1).koszulTwist 1) ∘ₗ E_inv =
      E_inv ∘ₗ TauCeti.TensorWords.map (((barIdealGrading eA).shift 1).koszulTwist 1) := by
    rw [hEinv, ← TauCeti.TensorWords.map_comp, ← TauCeti.TensorWords.map_comp]
    congr 1
    refine LinearMap.ext fun x ↦ ?_
    have hkt' := (isHomogeneous_augIdealEquiv_symm eA).koszulTwist_apply 1 x
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] at hkt'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      TauCeti.InternalGrading.koszulTwist_one_shift_one, LinearMap.neg_apply, map_neg, neg_inj]
    exact hkt'
  have hcod := TauCeti.TensorWords.isGradedCoderivation_iff.mp
    eA.toAInfinityAugmentation.reducedAlgebra.isGradedCoderivation_coaugmentedBarDifferential
  rw [TauCeti.TensorWords.isGradedCoderivation_iff, barDiff]
  calc
    TauCeti.TensorWords.deconcatenation R _ ∘ₗ
        (E ∘ₗ eA.toAInfinityAugmentation.reducedAlgebra.coaugmentedBarDifferential ∘ₗ E_inv)
        = (TensorProduct.map E E ∘ₗ TauCeti.TensorWords.deconcatenation R _) ∘ₗ
            (eA.toAInfinityAugmentation.reducedAlgebra.coaugmentedBarDifferential ∘ₗ E_inv) := by
          rw [← LinearMap.comp_assoc, hΔE]
    _ = TensorProduct.map E E ∘ₗ ((TauCeti.TensorWords.deconcatenation R _ ∘ₗ
          eA.toAInfinityAugmentation.reducedAlgebra.coaugmentedBarDifferential) ∘ₗ E_inv) := by
          simp only [LinearMap.comp_assoc]
    _ = _ := by
          rw [hcod, LinearMap.add_comp, LinearMap.comp_add]
          congr 1
          · simp only [LinearMap.rTensor_def, LinearMap.comp_assoc, hΔEinv]
            simp only [← LinearMap.comp_assoc]
            congr 1
            rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.comp_id, h_E_inv]
          · simp only [LinearMap.lTensor_def, LinearMap.rTensor_def, LinearMap.comp_assoc, hΔEinv]
            simp only [← LinearMap.comp_assoc]
            congr 1
            rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
              ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.comp_id,
              LinearMap.id_comp, LinearMap.comp_id]
            congr 2
            rw [LinearMap.comp_assoc, hkt, ← LinearMap.comp_assoc, h_E_inv, LinearMap.id_comp]

/-- The reduced bar construction `B(A)` is a conilpotent coaugmented differential graded coalgebra.
-/
theorem isConilpotentCoaugDGCoalgebra_bar (eA : TauCeti.DGAlgAugmentation hA) :
    IsConilpotentCoaugDGCoalgebra (barGrading eA) (barDiff eA) where
  isHomogeneous_comul := by
    rw [TauCeti.TensorWords.comul_eq_deconcatenation, barGrading]
    exact TauCeti.TensorWords.isHomogeneous_deconcatenation ((barIdealGrading eA).shift 1)
  isHomogeneous_counit := by
    rw [TauCeti.TensorWords.counit_eq_counit, TauCeti.LinearMap.isHomogeneous_def]
    intro p w hw
    rw [add_zero, TauCeti.mem_trivialGrading_iff]
    by_cases hp : p = 0
    · exact Or.inl hp
    · rw [barGrading_piece] at hw
      exact Or.inr (TauCeti.TensorWords.counit_eq_zero_of_mem_gradedPiece
        ((barIdealGrading eA).shift 1) hw hp)
  coaugUnit_mem_zero := by
    rw [TauCeti.TensorWords.coaugUnit_eq_one, barGrading_piece]
    exact TauCeti.TensorWords.one_mem_gradedPiece ((barIdealGrading eA).shift 1)
  map_mem hx := (isHomogeneous_barDiff eA).map_mem hx
  sq_zero w := LinearMap.congr_fun (barDiff_sq eA) w
  map_coaugUnit := by
    rw [TauCeti.TensorWords.coaugUnit_eq_one, barDiff_one]
  comul_differential := by
    have h := (TauCeti.TensorWords.isGradedCoderivation_iff.mp (isGradedCoderivation_barDiff eA))
    rw [TauCeti.TensorWords.comul_eq_deconcatenation]
    change TauCeti.TensorWords.deconcatenation R _ ∘ₗ barDiff eA =
      ((barDiff eA).rTensor _ + TensorProduct.map ((barGrading eA).koszulTwist 1) (barDiff eA)) ∘ₗ
        TauCeti.TensorWords.deconcatenation R _
    rw [barGrading, TauCeti.TensorWords.koszulTwist_grading, LinearMap.add_comp, h]
    congr 1
    rw [LinearMap.lTensor_def, LinearMap.rTensor_def,
      ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  isConilpotent := TensorWords.isConilpotentCoaugmented R eA.augmentationIdeal.toSubmodule

end BarConstruction

/-! ### 2. Universal Properties and the Bar--Cobar Adjunction -/

section UniversalProperties

variable {R : Type uR} {C : Type uC} {A : Type uA}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [Coalgebra.Coaugmented R C]
  {G : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}
  [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}

private theorem cobarAug_eq_cobarAugmentation (hC : IsCoaugDGCoalgebra G dC) :
    cobarAug hC = (isNonCounitalDGCoalgebra_kerCounit hC).cobarAugmentation := by
  refine (isNonCounitalDGCoalgebra_kerCounit hC).cobarHom_ext _ fun x ↦ ?_
  rw [cobarAug_ι, TauCeti.IsNonCounitalDGCoalgebra.cobarAugmentation_ι]

/-- Non-augmented cobar universal property: DG algebra morphisms `Ω C → A` correspond bijectively
to twisting morphisms `C →ₗ[R] A`. -/
def cobarNonAugUniversalEquiv (hC : IsCoaugDGCoalgebra G dC) (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    TauCeti.DGAlgHom (cobarDGA hC) hA ≃ {τ : C →ₗ[R] A // IsTwistingMorphism G dC 𝒜 dA τ} :=
  ((isNonCounitalDGCoalgebra_kerCounit hC).cobarTwistingCochainEquiv hA).trans
    (twistingMorphismEquivTwistingCochain hC).symm

@[simp] theorem cobarNonAugUniversalEquiv_apply (hC : IsCoaugDGCoalgebra G dC)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) (φ : TauCeti.DGAlgHom (cobarDGA hC) hA) (c : C) :
    (cobarNonAugUniversalEquiv hC hA φ).val c =
      -φ (TensorAlgebra.ι R (Coalgebra.coaugProjKer R C c)) := by
  simp [cobarNonAugUniversalEquiv]

@[simp] theorem cobarNonAugUniversalEquiv_symm_ι (hC : IsCoaugDGCoalgebra G dC)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) (τ : {τ : C →ₗ[R] A // IsTwistingMorphism G dC 𝒜 dA τ})
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    (cobarNonAugUniversalEquiv hC hA).symm τ (TensorAlgebra.ι R x) = -τ.val x.1 := by
  simp [cobarNonAugUniversalEquiv]

/-- **Augmented cobar universal property**: augmentation-preserving DG algebra morphisms
`Ω C → A` correspond bijectively to augmented twisting morphisms `C →ₗ[R] A`. -/
def cobarUniversalEquiv (hC : IsCoaugDGCoalgebra G dC) {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA) :
    {φ : TauCeti.DGAlgHom (cobarDGA hC) hA // eA.comp φ = cobarAug hC} ≃
      {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ} :=
  (Equiv.subtypeEquivRight fun φ ↦ by rw [cobarAug_eq_cobarAugmentation hC]).trans
    (((isNonCounitalDGCoalgebra_kerCounit hC).augmentedCobarTwistingCochainEquiv eA).trans
      (augmentedTwistingMorphismEquiv hC eA).symm)

@[simp] theorem cobarUniversalEquiv_apply (hC : IsCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (φ : {φ : TauCeti.DGAlgHom (cobarDGA hC) hA // eA.comp φ = cobarAug hC}) (c : C) :
    (cobarUniversalEquiv hC eA φ).val c =
      -φ.val (TensorAlgebra.ι R (Coalgebra.coaugProjKer R C c)) := by
  simp [cobarUniversalEquiv]

@[simp] theorem cobarUniversalEquiv_symm_ι (hC : IsCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (τ : {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ})
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    ((cobarUniversalEquiv hC eA).symm τ).val (TensorAlgebra.ι R x) = -τ.val x.1 := by
  simp [cobarUniversalEquiv]

/-- The **universal twisting morphism** `C →ₗ[R] Ω C` associated to `id_{Ω C}`. -/
def universalCobarTwisting (hC : IsCoaugDGCoalgebra G dC) :
    C →ₗ[R] TensorAlgebra R (LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :=
  (cobarUniversalEquiv hC (cobarAug hC)
    ⟨TauCeti.DGAlgHom.id (cobarDGA hC), TauCeti.DGAlgHom.comp_id _⟩).val

@[simp] theorem universalCobarTwisting_apply (hC : IsCoaugDGCoalgebra G dC) (c : C) :
    universalCobarTwisting hC c = -TensorAlgebra.ι R (Coalgebra.coaugProjKer R C c) := by
  simp [universalCobarTwisting]

/-- The universal cobar twisting morphism `C →ₗ[R] Ω C` is an augmented twisting morphism. -/
theorem isAugmentedTwistingMorphism_universalCobarTwisting (hC : IsCoaugDGCoalgebra G dC) :
    IsAugmentedTwistingMorphism G dC (cobarAug hC) (universalCobarTwisting hC) :=
  (cobarUniversalEquiv hC (cobarAug hC)
    ⟨TauCeti.DGAlgHom.id (cobarDGA hC), TauCeti.DGAlgHom.comp_id _⟩).property

/-- The **universal twisting morphism** `B(A) →ₗ[R] A`, sending `[a]` to `σ_A(a)`. -/
def universalBarTwisting {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    BarCarrier eA →ₗ[R] A :=
  (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1 ∘ₗ
    eA.augmentationIdeal.toSubmodule.subtype ∘ₗ
    TauCeti.TensorWords.letter R eA.augmentationIdeal.toSubmodule

/-- Evaluation of the universal bar twisting morphism on a bar word. -/
theorem universalBarTwisting_apply {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA) (w : BarCarrier eA) :
    universalBarTwisting eA w =
      (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1
        ((TauCeti.TensorWords.letter R eA.augmentationIdeal.toSubmodule w :
          eA.augmentationIdeal.toSubmodule) : A) := by
  rw [universalBarTwisting]
  rfl

private def barRedEquiv {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.ReducedTensorWords R eA.toAInfinityAugmentation.augmentationIdeal ≃ₗ[R]
      TauCeti.ReducedTensorWords R eA.augmentationIdeal.toSubmodule :=
  TauCeti.ReducedTensorWords.mapEquiv (augIdealEquiv eA)

private def barKerMap {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    LinearMap.ker (Coalgebra.counit (R := R) (A := BarCarrier eA)) →ₗ[R]
      TauCeti.ReducedTensorWords R eA.toAInfinityAugmentation.augmentationIdeal :=
  (barRedEquiv eA).symm.toLinearMap ∘ₗ
    TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule ∘ₗ
    (LinearMap.ker (Coalgebra.counit (R := R) (A := BarCarrier eA))).subtype

private theorem barKerMap_isHomogeneous {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.LinearMap.IsHomogeneous (barKerMap eA)
      (reducedCoalgebraGrading (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra).piece
      (TauCeti.ReducedTensorWords.grading
        (eA.toAInfinityAugmentation.reducedAlgebra.grading.shift 1)).piece 0 := by
  let hB := (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro D x hx
  rw [add_zero]
  rw [mem_reducedCoalgebraGrading_piece, barGrading_piece] at hx
  have h1 := (TauCeti.TensorWords.isHomogeneous_reducedProjection
    ((barIdealGrading eA).shift 1)).map_mem hx
  rw [add_zero] at h1
  change (barRedEquiv eA).symm
      (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule x.1) ∈
    (TauCeti.ReducedTensorWords.grading
      (eA.toAInfinityAugmentation.reducedAlgebra.grading.shift 1)).piece D
  rw [TauCeti.ReducedTensorWords.grading_piece]
  refine TauCeti.ReducedTensorWords.gradedPiece_induction (motive := fun w ↦
    (barRedEquiv eA).symm w ∈ TauCeti.ReducedTensorWords.gradedPiece
      (eA.toAInfinityAugmentation.reducedAlgebra.grading.shift 1) D) h1 ?_ ?_ ?_
  · intro n hn d y hy hD
    rw [← hD, barRedEquiv, TauCeti.ReducedTensorWords.mapEquiv_symm_apply,
      TauCeti.ReducedTensorWords.map_of_tprod]
    refine TauCeti.ReducedTensorWords.mem_gradedPiece_of_tprod _ hn _ d fun i ↦ ?_
    rw [TauCeti.InternalGrading.shift_piece]
    have hyi := hy i
    rw [TauCeti.InternalGrading.shift_piece] at hyi
    simpa only [add_zero] using (isHomogeneous_augIdealEquiv_symm eA).map_mem hyi
  · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
  · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu

private theorem barKerMap_comul {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    :
    TauCeti.ReducedTensorWords.deconcatenation R eA.toAInfinityAugmentation.augmentationIdeal ∘ₗ
        barKerMap eA =
      TensorProduct.map (barKerMap eA) (barKerMap eA) ∘ₗ
        Coalgebra.kerCounitComul R (BarCarrier eA) := by
  let ε := eA.toAInfinityAugmentation
  let E_red := barRedEquiv eA
  let I_B := LinearMap.ker (Coalgebra.counit (R := R) (A := BarCarrier eA))
  refine LinearMap.ext fun x ↦ ?_
  have hsub := LinearMap.congr_fun
    (Coalgebra.map_subtype_comp_kerCounitComul R (BarCarrier eA)) x
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, Coalgebra.reducedComul_apply,
    TauCeti.TensorWords.comul_eq_deconcatenation, TauCeti.TensorWords.coaugUnit_eq_one,
    TauCeti.TensorWords.counit_eq_counit] at hsub
  have hproj := congrArg (TensorProduct.map
      (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)
      (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)) hsub
  simp only [map_sub, TensorProduct.map_tmul, TauCeti.TensorWords.reducedProjection_one,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero] at hproj
  have hproj' :
      TensorProduct.map
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)
          (TensorProduct.map I_B.subtype I_B.subtype
            (Coalgebra.kerCounitComul R (BarCarrier eA) x)) =
        TauCeti.ReducedTensorWords.deconcatenation R eA.augmentationIdeal.toSubmodule
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule x.1) := by
    have h1 : TensorProduct.map
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)
          (TensorProduct.map I_B.subtype I_B.subtype
            (Coalgebra.kerCounitComul R (BarCarrier eA) x)) =
        TensorProduct.map
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule)
          (TauCeti.TensorWords.deconcatenation R eA.augmentationIdeal.toSubmodule x.1) :=
      hproj.trans (by abel)
    rw [h1, ← LinearMap.comp_apply (TensorProduct.map _ _),
      TauCeti.TensorWords.map_reducedProjection_comp_deconcatenation, LinearMap.comp_apply]
  have hproj_sub :
      TensorProduct.map
        (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule ∘ₗ I_B.subtype)
        (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule ∘ₗ I_B.subtype)
        (Coalgebra.kerCounitComul R (BarCarrier eA) x) =
      TauCeti.ReducedTensorWords.deconcatenation R eA.augmentationIdeal.toSubmodule
        (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule x.1) := by
    rw [← TensorProduct.map_map]; exact hproj'
  have hEred_symm := TauCeti.ReducedTensorWords.deconcatenation_natural (R := R)
    (augIdealEquiv eA).symm.toLinearMap
  have hEred_symm_eq : E_red.symm.toLinearMap =
      TauCeti.ReducedTensorWords.map (R := R) (augIdealEquiv eA).symm.toLinearMap :=
    LinearMap.ext fun y ↦ TauCeti.ReducedTensorWords.mapEquiv_symm_apply _ y
  have hEred_pt : ∀ y, E_red.symm y =
      TauCeti.ReducedTensorWords.map (R := R) (augIdealEquiv eA).symm.toLinearMap y :=
    fun y ↦ TauCeti.ReducedTensorWords.mapEquiv_symm_apply _ y
  calc
    TauCeti.ReducedTensorWords.deconcatenation R ε.augmentationIdeal (barKerMap eA x)
        = TauCeti.ReducedTensorWords.deconcatenation R ε.augmentationIdeal
            (TauCeti.ReducedTensorWords.map (R := R) (augIdealEquiv eA).symm.toLinearMap
              (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule x.1)) := by
          change TauCeti.ReducedTensorWords.deconcatenation R ε.augmentationIdeal
            (E_red.symm _) = _; rw [hEred_pt]
          simp only [LinearMap.comp_apply, Submodule.coe_subtype]
    _ = TensorProduct.map E_red.symm.toLinearMap E_red.symm.toLinearMap
          (TauCeti.ReducedTensorWords.deconcatenation R eA.augmentationIdeal.toSubmodule
            (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule x.1)) := by
          rw [hEred_symm_eq]; exact LinearMap.congr_fun hEred_symm _
    _ = TensorProduct.map (barKerMap eA) (barKerMap eA)
          (Coalgebra.kerCounitComul R (BarCarrier eA) x) := by
          rw [← hproj_sub, TensorProduct.map_map]; rfl

private theorem tensorWords_reducedProjection_comp_map {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    TauCeti.TensorWords.reducedProjection R N ∘ₗ TauCeti.TensorWords.map f =
      TauCeti.ReducedTensorWords.map (R := R) f ∘ₗ TauCeti.TensorWords.reducedProjection R M := by
  refine TauCeti.TensorWords.linearMap_ext R M fun n z ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [TauCeti.TensorWords.map_of]
  · simp only [LinearMap.comp_apply]
    rw [TauCeti.TensorWords.map_of, PiTensorProduct.map_tprod,
      TauCeti.TensorWords.reducedProjection_of_of_pos R N hn,
      TauCeti.TensorWords.reducedProjection_of_of_pos R M hn,
      TauCeti.ReducedTensorWords.map_of_tprod]

private theorem barKerMap_diff {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    eA.toAInfinityAugmentation.reducedAlgebra.barDifferential ∘ₗ barKerMap eA =
      barKerMap eA ∘ₗ
        reducedCoalgebraDiff (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra := by
  let hB := (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra
  let ε := eA.toAInfinityAugmentation
  let E_red := barRedEquiv eA
  refine LinearMap.ext fun x ↦ ?_
  have hd_sub : (reducedCoalgebraDiff hB x : BarCarrier eA) = barDiff eA x.1 :=
    coe_reducedCoalgebraDiff_apply hB x
  have hbar_E : (barWordsEquiv eA).symm.toLinearMap ∘ₗ
      (TauCeti.TensorWords.reducedInclusion R eA.augmentationIdeal.toSubmodule) =
      TauCeti.TensorWords.reducedInclusion R ε.augmentationIdeal ∘ₗ E_red.symm.toLinearMap := by
    refine TauCeti.ReducedTensorWords.linearMap_ext R eA.augmentationIdeal.toSubmodule
      fun n z ↦ ?_
    change (barWordsEquiv eA).symm (TauCeti.TensorWords.reducedInclusion R _
        (TauCeti.ReducedTensorWords.of R _ n (PiTensorProduct.tprod R z))) =
      TauCeti.TensorWords.reducedInclusion R _ (E_red.symm
        (TauCeti.ReducedTensorWords.of R _ n (PiTensorProduct.tprod R z)))
    dsimp only [E_red, barRedEquiv]
    rw [TauCeti.TensorWords.reducedInclusion_of, barWordsEquiv,
      TauCeti.TensorWords.mapCoalgEquiv_symm_apply, TauCeti.TensorWords.map_of,
      PiTensorProduct.map_tprod, TauCeti.ReducedTensorWords.mapEquiv_symm_apply,
      TauCeti.ReducedTensorWords.map_of_tprod, TauCeti.TensorWords.reducedInclusion_of]
  have h1 :
      TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule (barDiff eA x.1) =
        E_red (ε.reducedAlgebra.barDifferential (barKerMap eA x)) := by
    rw [barDiff, LinearMap.comp_apply, LinearMap.comp_apply]
    have hproj := LinearMap.congr_fun
      (tensorWords_reducedProjection_comp_map (augIdealEquiv eA).toLinearMap)
      (ε.reducedAlgebra.coaugmentedBarDifferential ((barWordsEquiv eA).symm x.1))
    have hbar_app : ∀ w, (barWordsEquiv eA) w =
        TauCeti.TensorWords.map (augIdealEquiv eA).toLinearMap w := fun w ↦
      TauCeti.TensorWords.mapCoalgEquiv_apply (augIdealEquiv eA) w
    have hEred_app : ∀ w,
        TauCeti.ReducedTensorWords.map (R := R) (augIdealEquiv eA).toLinearMap w = E_red w :=
      fun w ↦ (TauCeti.ReducedTensorWords.mapEquiv_apply (augIdealEquiv eA) w).symm
    change TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule
        ((barWordsEquiv eA)
          (ε.reducedAlgebra.coaugmentedBarDifferential ((barWordsEquiv eA).symm x.1))) = E_red _
    rw [hbar_app, ← LinearMap.comp_apply (TauCeti.TensorWords.reducedProjection R _), hproj,
      LinearMap.comp_apply, hEred_app]
    have hinc_proj :
        TauCeti.TensorWords.reducedInclusion R eA.augmentationIdeal.toSubmodule
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule x.1) = x.1 := by
      have hx := TauCeti.TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit R
        eA.augmentationIdeal.toSubmodule x.1
      have hx0 : TauCeti.TensorWords.counit R eA.augmentationIdeal.toSubmodule x.1 = 0 := by
        rw [← TauCeti.TensorWords.counit_eq_counit]
        exact LinearMap.mem_ker.mp x.2
      simpa only [hx0, map_zero, add_zero] using hx
    have hx_eq : (barWordsEquiv eA).symm x.1 =
        TauCeti.TensorWords.reducedInclusion R ε.augmentationIdeal (barKerMap eA x) := by
      conv_lhs => rw [← hinc_proj]
      exact LinearMap.congr_fun hbar_E _
    rw [hx_eq, ← LinearMap.comp_apply ε.reducedAlgebra.coaugmentedBarDifferential,
      TauCeti.AInfinityAlgebra.coaugmentedBarDifferential_comp_reducedInclusion,
      LinearMap.comp_apply, TauCeti.TensorWords.reducedProjection_reducedInclusion]
  calc
    ε.reducedAlgebra.barDifferential (barKerMap eA x)
        = E_red.symm (E_red (ε.reducedAlgebra.barDifferential (barKerMap eA x))) :=
          (E_red.symm_apply_apply _).symm
    _ = E_red.symm (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule
          (barDiff eA x.1)) := by rw [h1]
    _ = barKerMap eA (reducedCoalgebraDiff hB x) := by
          change E_red.symm (TauCeti.TensorWords.reducedProjection R _ (barDiff eA x.1)) =
            E_red.symm (TauCeti.TensorWords.reducedProjection R _ (reducedCoalgebraDiff hB x : _))
          rw [hd_sub]

private theorem barDiff_letter_twisting_eq {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA) :
    let hB := (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra
    TauCeti.IsTwistingCochain (reducedCoalgebraGrading hB) (Coalgebra.kerCounitComul R _)
      (reducedCoalgebraDiff hB) 𝒜 dA
      (universalBarTwisting eA ∘ₗ
        (LinearMap.ker (Coalgebra.counit (R := R) (A := BarCarrier eA))).subtype) := by
  intro hB
  let ε := eA.toAInfinityAugmentation
  let inc : TauCeti.AInfinityHom ε.reducedAlgebra
      hA.toIsNonUnitalDGAlgebra.toAInfinityAlgebra := ε.inclusion.toAInfinityHom
  have htw := (TauCeti.AInfinityAlgebra.homTwistingCochainEquiv ε.reducedAlgebra
    hA.toIsNonUnitalDGAlgebra inc).property
  have htw_comap := htw.comap (f := barKerMap eA) (barKerMap_isHomogeneous eA)
    (barKerMap_comul eA) (dD :=
      reducedCoalgebraDiff hB) (by simpa only [ε, hB] using barKerMap_diff eA)
  let I_B := LinearMap.ker (Coalgebra.counit (R := R) (A := BarCarrier eA))
  have heq : ((ε.reducedAlgebra.homTwistingCochainEquiv
        hA.toIsNonUnitalDGAlgebra inc).val : _ →ₗ[R] A) ∘ₗ barKerMap eA =
      universalBarTwisting eA ∘ₗ I_B.subtype := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, TauCeti.AInfinityAlgebra.homTwistingCochainEquiv_apply]
    simp only [universalBarTwisting_apply, Submodule.coe_subtype, inc,
      TauCeti.AInfinityStrictHom.taylor_toAInfinityHom,
      TauCeti.AInfinityAlgebra.Augmentation.inclusion_toLinearMap,
      TauCeti.TensorWords.letter_def, barKerMap, barRedEquiv, LinearEquiv.coe_coe,
      TauCeti.ReducedTensorWords.mapEquiv_symm, TauCeti.ReducedTensorWords.mapEquiv_apply,
      LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (TauCeti.ReducedTensorWords.letter _ _),
      TauCeti.ReducedTensorWords.letter_comp_map, LinearMap.comp_apply]
    rfl
  rwa [heq] at htw_comap

/-- `universalBarTwisting eA` is an augmented twisting morphism `B(A) →ₗ[R] A`. -/
theorem isAugmentedTwistingMorphism_universalBarTwisting {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA) :
    IsAugmentedTwistingMorphism (barGrading eA) (barDiff eA) eA (universalBarTwisting eA) := by
  let hB := (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra
  let τ₀ := universalBarTwisting eA ∘ₗ
    (LinearMap.ker (Coalgebra.counit (R := R) (A := BarCarrier eA))).subtype
  have hτ₀ : TauCeti.IsTwistingCochain (reducedCoalgebraGrading hB)
      (Coalgebra.kerCounitComul R (BarCarrier eA)) (reducedCoalgebraDiff hB) 𝒜 dA τ₀ :=
    barDiff_letter_twisting_eq eA
  have hmem : ∀ x, τ₀ x ∈ eA.augmentationIdeal := fun x ↦ by
    change (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1
      ((TauCeti.TensorWords.letter R eA.augmentationIdeal.toSubmodule x.1 :
        eA.augmentationIdeal.toSubmodule) : A) ∈ eA.augmentationIdeal
    rw [eA.mem_augmentationIdeal, eA.map_koszulTwist]
    exact eA.mem_augmentationIdeal.mp
      (TauCeti.TensorWords.letter R eA.augmentationIdeal.toSubmodule x.1).2
  have haug := ((augmentedTwistingMorphismEquiv hB eA).symm ⟨τ₀, hτ₀, hmem⟩).property
  have hτeq : ((augmentedTwistingMorphismEquiv hB eA).symm ⟨τ₀, hτ₀, hmem⟩).val =
      universalBarTwisting eA := by
    refine LinearMap.ext fun w ↦ ?_
    rw [augmentedTwistingMorphismEquiv_symm_apply]
    simp only [τ₀, LinearMap.comp_apply, Submodule.coe_subtype, universalBarTwisting_apply,
      TauCeti.TensorWords.letter_def]
    congr 2
    have hsplit : (Coalgebra.coaugProjKer R (BarCarrier eA) w : BarCarrier eA) =
        TauCeti.TensorWords.reducedInclusion R eA.augmentationIdeal.toSubmodule
          (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule w) := by
      have hw := TauCeti.TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit R
        eA.augmentationIdeal.toSubmodule w
      rw [Algebra.algebraMap_eq_smul_one, ← TauCeti.TensorWords.coaugUnit_eq_one,
        ← TauCeti.TensorWords.counit_eq_counit] at hw
      rw [Coalgebra.coe_coaugProjKer_apply, Coalgebra.coaugProj_apply]
      exact (eq_sub_of_add_eq hw).symm
    change TauCeti.ReducedTensorWords.letter R eA.augmentationIdeal.toSubmodule
        (TauCeti.TensorWords.reducedProjection R eA.augmentationIdeal.toSubmodule
          (Coalgebra.coaugProjKer R (BarCarrier eA) w : BarCarrier eA)) = _
    rw [hsplit, TauCeti.TensorWords.reducedProjection_reducedInclusion]
  rwa [hτeq] at haug

private def barLiftLetterMap {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    {τ : C →ₗ[R] A} (hτ : IsAugmentedTwistingMorphism G dC eA τ) :
    LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R]
      eA.augmentationIdeal.toSubmodule :=
  (((TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1 ∘ₗ τ) ∘ₗ
    (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype).codRestrict
    eA.augmentationIdeal.toSubmodule fun x ↦ by
      change (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1 (τ x.1) ∈
        eA.augmentationIdeal
      rw [eA.mem_augmentationIdeal, eA.map_koszulTwist]
      exact eA.mem_augmentationIdeal.mp (hτ.mem_augmentationIdeal x.1)

private theorem barLiftLetterMap_isHomogeneous (hC : IsCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    {τ : C →ₗ[R] A} (hτ : IsAugmentedTwistingMorphism G dC eA τ) :
    TauCeti.LinearMap.IsHomogeneous (barLiftLetterMap eA hτ) (reducedCoalgebraGrading hC).piece
      ((barIdealGrading eA).shift 1).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro q x hx
  rw [add_zero, TauCeti.InternalGrading.shift_piece, mem_barIdealGrading_piece]
  have hxG : (x : C) ∈ G.piece q := (mem_reducedCoalgebraGrading_piece hC).mp hx
  have hτx : τ x.1 ∈ 𝒜 (q + 1) := hτ.isHomogeneous.map_mem hxG
  change (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1 (τ x.1) ∈ 𝒜 (q + 1)
  have hkt := (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist_mem_piece
    (show τ x.1 ∈ (TauCeti.InternalGrading.ofDecomposition 𝒜).piece (q + 1) by
      simpa only [TauCeti.InternalGrading.ofDecomposition_piece] using hτx) 1
  simpa only [TauCeti.InternalGrading.ofDecomposition_piece] using hkt

private theorem cofreeLift_mem_gradedPiece_of_mem {D M : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup M] [Module R M] {GD : TauCeti.InternalGrading R D ℤ}
    {GM : TauCeti.InternalGrading R M ℤ} {δ : D →ₗ[R] D ⊗[R] D}
    (hδ : TauCeti.LinearMap.IsHomogeneous δ GD.piece (GD.tensorProduct GD).piece 0)
    (hconn : InfinitesimalBialgebra.IsConnectedCoalgebra δ) {ψ : D →ₗ[R] M}
    (hψ : TauCeti.LinearMap.IsHomogeneous ψ GD.piece GM.piece 0)
    {p : ℤ} {x : D} (hx : x ∈ GD.piece p) :
    ReducedTensorWords.cofreeLift hconn ψ x ∈ TauCeti.ReducedTensorWords.gradedPiece GM p := by
  let tpPiece (n : ℕ) (r : ℤ) : Submodule R (TensorPower R n M) :=
    Submodule.span R {t | ∃ (d : Fin n → ℤ) (y : Fin n → M),
      (∀ i, y i ∈ GM.piece (d i)) ∧ ∑ i, d i = r ∧ t = PiTensorProduct.tprod R y}
  have htp_of {n : ℕ} (hn : 0 < n) {r : ℤ} {t : TensorPower R n M} (ht : t ∈ tpPiece n r) :
      TauCeti.ReducedTensorWords.of R M ⟨n,
        hn⟩ t ∈ TauCeti.ReducedTensorWords.gradedPiece GM r := by
    induction ht using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨d, y, hy, hd, rfl⟩ := h
      exact hd ▸ TauCeti.ReducedTensorWords.mem_gradedPiece_of_tprod GM hn y d hy
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul c _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  have htp_mul {a b : ℕ} {r s : ℤ} {t₁ : TensorPower R a M} {t₂ : TensorPower R b M}
      (ht₁ : t₁ ∈ tpPiece a r) (ht₂ : t₂ ∈ tpPiece b s) :
      TensorPower.mulEquiv (t₁ ⊗ₜ[R] t₂) ∈ tpPiece (a + b) (r + s) := by
    induction ht₁ using Submodule.span_induction with
    | mem _ h1 =>
      obtain ⟨d₁, y₁, hy₁, hd₁, rfl⟩ := h1
      induction ht₂ using Submodule.span_induction with
      | mem _ h2 =>
        obtain ⟨d₂, y₂, hy₂, hd₂, rfl⟩ := h2
        rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
        refine Submodule.subset_span ⟨Fin.append d₁ d₂, Fin.append y₁ y₂, fun i ↦ ?_, ?_, rfl⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
          · simpa only [Fin.append_left] using hy₁ i
          · simpa only [Fin.append_right] using hy₂ i
        · simp [Fin.sum_univ_add, hd₁, hd₂]
      | zero => simp
      | add _ _ _ _ hu hv => rw [TensorProduct.tmul_add, map_add]; exact add_mem hu hv
      | smul c _ _ hu => rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ c hu
    | zero => simp
    | add _ _ _ _ hu hv => rw [TensorProduct.add_tmul, map_add]; exact add_mem hu hv
    | smul c _ _ hu =>
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem _ c hu
  have hterm : ∀ (i : ℕ) (q : ℤ) (y : D), y ∈ GD.piece q →
      InfinitesimalBialgebra.iteratedTensorEquivTensorPower R M i
        (InfinitesimalBialgebra.iteratedTensorMap ψ i
          (InfinitesimalBialgebra.iteratedComul δ i y)) ∈ tpPiece (i + 1) q := by
    intro i
    induction i with
    | zero =>
      intro q y hy
      rw [InfinitesimalBialgebra.iteratedComul_zero, InfinitesimalBialgebra.iteratedTensorMap_zero,
        InfinitesimalBialgebra.iteratedTensorEquivTensorPower_zero_apply]
      refine Submodule.subset_span ⟨fun _ ↦ q, fun _ ↦ ψ y, fun _ ↦ ?_, by simp, rfl⟩
      simpa only [add_zero] using hψ.map_mem hy
    | succ i ih =>
      intro q y hy
      have hδy : δ y ∈ (GD.tensorProduct GD).piece q := by
        simpa only [add_zero] using hδ.map_mem hy
      rw [InfinitesimalBialgebra.iteratedComul_succ]
      refine GD.tensorProduct_piece_le GD (C := (tpPiece (i + 1 + 1) q).comap
        ((InfinitesimalBialgebra.iteratedTensorEquivTensorPower R M (i + 1)).toLinearMap ∘ₗ
          InfinitesimalBialgebra.iteratedTensorMap ψ (i + 1) ∘ₗ
          (InfinitesimalBialgebra.iteratedComul δ i).rTensor D)) (fun r a ha b hb ↦ ?_) hδy
      rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        InfinitesimalBialgebra.iteratedTensorMap_succ, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, InfinitesimalBialgebra.iteratedTensorEquivTensorPower_succ_tmul]
      have ha' := ih r a ha
      have hb' : (TauCeti.TensorPower.oneEquiv R M).symm (ψ b) ∈ tpPiece 1 (q - r) := by
        rw [TauCeti.TensorPower.oneEquiv_symm_apply]
        refine Submodule.subset_span ⟨fun _ ↦ q - r, fun _ ↦ ψ b, fun _ ↦ ?_, by simp, rfl⟩
        simpa only [add_zero] using hψ.map_mem hb
      simpa only [add_sub_cancel] using htp_mul ha' hb'
  obtain ⟨m, hm⟩ := (InfinitesimalBialgebra.isConnectedCoalgebra_iff δ).mp hconn x
  rw [ReducedTensorWords.cofreeLift_eq_sum_of_mem_primFiltration hconn ψ hm]
  exact Submodule.sum_mem _ fun i _ ↦ htp_of i.succ_pos (hterm i p x hx)

private theorem barLift_isHomogeneous (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    {τ : C →ₗ[R] A} (hτ : IsAugmentedTwistingMorphism G dC eA τ) :
    let F := TensorWords.cofreeCoalgHom hC.isConilpotent (barLiftLetterMap eA hτ)
    ∀ {p : ℤ} {c : C}, c ∈ G.piece p → F c ∈ (barGrading eA).piece p := by
  intro F p c hc
  rw [TensorWords.cofreeCoalgHom_apply]
  refine add_mem ?_ ?_
  · rw [TauCeti.TensorWords.coaugmentation_apply, Algebra.algebraMap_eq_smul_one]
    by_cases hp : p = 0
    · subst hp
      rw [barGrading_piece]
      exact Submodule.smul_mem _ _ (TauCeti.TensorWords.one_mem_gradedPiece _)
    · rw [hC.counit_eq_zero_of_mem hc hp, zero_smul]
      exact zero_mem _
  · rw [barGrading_piece]
    refine TauCeti.TensorWords.mem_gradedPiece_of_reducedInclusion ?_
    have hx_piece : Coalgebra.coaugProjKer R C c ∈
        (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).piece p := by
      simpa only [add_zero] using (isHomogeneous_coaugProjKer hC.toIsCoaugDGCoalgebra).map_mem hc
    exact cofreeLift_mem_gradedPiece_of_mem
      (isNonCounitalDGCoalgebra_kerCounit hC.toIsCoaugDGCoalgebra).isHomogeneous_comul
      hC.isConilpotent.isConnectedCoalgebra_kerCounitComul
      (barLiftLetterMap_isHomogeneous hC.toIsCoaugDGCoalgebra eA hτ) hx_piece

private theorem barLift_map_d (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    {τ : C →ₗ[R] A} (hτ : IsAugmentedTwistingMorphism G dC eA τ) :
    let F := TensorWords.cofreeCoalgHom hC.isConilpotent (barLiftLetterMap eA hτ)
    ∀ c : C, barDiff eA (F c) = F (dC c) := by
  intro F
  let I_A := eA.augmentationIdeal.toSubmodule
  have hF_coalg : CoalgHom.PreservesCoaug F :=
    TensorWords.preservesCoaug_cofreeCoalgHom hC.isConilpotent _
  have hF_one : F (Coalgebra.coaugUnit R C) = 1 :=
    (TensorWords.preservesCoaug_tensorWords_iff (K := R) (C := C) (M := I_A)).mp hF_coalg
  have hF_hom : ∀ {p : ℤ} {c : C}, c ∈ G.piece p → F c ∈ (barGrading eA).piece p :=
    barLift_isHomogeneous hC eA hτ
  have hF_twist (c : C) : (barGrading eA).koszulTwist 1 (F c) = F (G.koszulTwist 1 c) := by
    have hhom : TauCeti.LinearMap.IsHomogeneous (F : C →ₗ[R] BarCarrier eA)
        G.piece (barGrading eA).piece 0 :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun p c hc ↦ by
        simpa only [add_zero, LinearMap.coe_ofClass] using hF_hom hc
    have hkt := hhom.koszulTwist_apply 1 c
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
      CoalgHom.coe_linearMapOfClass] at hkt
    exact hkt
  have hτ_F (c : C) (hc : c ∈ LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
      universalBarTwisting eA (F c) = τ c := by
    have hlet := LinearMap.congr_fun
      (TensorWords.letter_comp_cofreeCoalgHom_subtype hC.isConilpotent (barLiftLetterMap eA hτ))
      ⟨c, hc⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, CoalgHom.coe_linearMapOfClass] at hlet
    rw [universalBarTwisting_apply, hlet]
    exact (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist_koszulTwist 1 (τ c)
  let F₀ : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R]
      TauCeti.ReducedTensorWords R I_A :=
    TauCeti.TensorWords.reducedProjection R I_A ∘ₗ (F : C →ₗ[R] BarCarrier eA) ∘ₗ
      (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype
  let b₀ : TauCeti.ReducedTensorWords R I_A →ₗ[R] TauCeti.ReducedTensorWords R I_A :=
    TauCeti.TensorWords.restrictReduced (barDiff eA)
  let D : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R]
      TauCeti.ReducedTensorWords R I_A :=
    b₀ ∘ₗ F₀ - F₀ ∘ₗ reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra
  have hred_F (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
      TauCeti.TensorWords.reducedInclusion R I_A (F₀ x) = F x.1 := by
    have hx := TauCeti.TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit R
      I_A (F x.1)
    have hc0 : TauCeti.TensorWords.counit R I_A (F x.1) = 0 := by
      rw [← TauCeti.TensorWords.counit_eq_counit, CoalgHomClass.counit_comp_apply]
      exact LinearMap.mem_ker.mp x.2
    simpa only [F₀, LinearMap.comp_apply, Submodule.coe_subtype, CoalgHom.coe_linearMapOfClass,
      hc0, map_zero, add_zero] using hx
  have hred_b (w : BarCarrier eA) :
      TauCeti.TensorWords.reducedProjection R I_A (barDiff eA w) =
        b₀ (TauCeti.TensorWords.reducedProjection R I_A w) := by
    have h_ext : TauCeti.TensorWords.extendReduced b₀ = barDiff eA :=
      TauCeti.TensorWords.extendReduced_restrictReduced (barDiff eA)
        (isGradedCoderivation_barDiff eA).counit_comp (barDiff_one eA)
    conv_lhs => rw [← h_ext, TauCeti.TensorWords.extendReduced_apply,
      TauCeti.TensorWords.reducedProjection_reducedInclusion]
  have hτ_F_gen (c : C) : universalBarTwisting eA (F c) = τ c := by
    have hsplit : c = Coalgebra.counit (R := R) c • Coalgebra.coaugUnit R C +
        (Coalgebra.coaugProjKer R C c : C) := by simp [Coalgebra.coaugProj_apply]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    have h1 : universalBarTwisting eA 1 = 0 := by
      rw [universalBarTwisting_apply, TauCeti.TensorWords.letter_one, Submodule.coe_zero, map_zero]
    simp only [map_add, map_smul, hF_one, hτ.map_coaugUnit, h1, smul_zero, zero_add]
    exact hτ_F _ (Coalgebra.coaugProjKer R C c).2
  have hD_letter : ∀ x : LinearMap.ker (Coalgebra.counit (R := R) (A := C)),
      TauCeti.ReducedTensorWords.letter R I_A (D x) = 0 := by
    intro x
    apply Subtype.ext
    apply Function.LeftInverse.injective (g := (TauCeti.InternalGrading.ofDecomposition
      𝒜).koszulTwist 1) fun y ↦
      (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist_koszulTwist 1 y
    rw [Submodule.coe_zero, map_zero]
    have hD_eq : TauCeti.ReducedTensorWords.letter R I_A (D x) =
        TauCeti.TensorWords.letter R I_A (barDiff eA (F x.1)) -
          TauCeti.TensorWords.letter R I_A (F (dC x.1)) := by
      simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, b₀,
        TauCeti.TensorWords.restrictReduced_apply, hred_F]
      simp only [F₀, LinearMap.comp_apply, Submodule.coe_subtype, CoalgHom.coe_linearMapOfClass,
        coe_reducedCoalgebraDiff_apply]
      simp only [TauCeti.TensorWords.letter_def, LinearMap.comp_apply]
    have hsub_eq := congrArg (fun u : I_A ↦
      (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1 (u : A)) hD_eq
    dsimp only [I_A] at hsub_eq
    simp only [Submodule.coe_sub, map_sub] at hsub_eq
    rw [← universalBarTwisting_apply eA (barDiff eA (F x.1)),
      ← universalBarTwisting_apply eA (F (dC x.1))] at hsub_eq
    rw [hsub_eq]
    have htw_B := (isAugmentedTwistingMorphism_universalBarTwisting eA).equation (F x.1)
    have htw_C := hτ.equation x.1
    have hquad :
        LinearMap.mul' R A (TensorProduct.map
          (universalBarTwisting eA ∘ₗ (barGrading eA).koszulTwist 1)
          (universalBarTwisting eA) (Coalgebra.comul (R := R) (F x.1))) =
        LinearMap.mul' R A (TensorProduct.map
          (τ ∘ₗ G.koszulTwist 1) τ (Coalgebra.comul (R := R) x.1)) := by
      rw [← CoalgHomClass.map_comp_comul_apply F x.1, TensorProduct.map_map]
      congr 1
      have hL : (universalBarTwisting eA ∘ₗ (barGrading eA).koszulTwist 1) ∘ₗ
          (F : C →ₗ[R] BarCarrier eA) = τ ∘ₗ G.koszulTwist 1 :=
        LinearMap.ext fun c ↦ by
          simp only [LinearMap.comp_apply, CoalgHom.coe_linearMapOfClass, hF_twist, hτ_F_gen]
      have hR : universalBarTwisting eA ∘ₗ (F : C →ₗ[R] BarCarrier eA) = τ :=
        LinearMap.ext hτ_F_gen
      rw [hL, hR]
    rw [hτ_F x.1 x.2, hquad] at htw_B
    rw [hτ_F (dC x.1) (hC.diff_mem_ker_counit x.1)]
    have h12 : universalBarTwisting eA (barDiff eA (F x.1)) = τ (dC x.1) := by
      change (dA (τ x.1) + universalBarTwisting eA (barDiff eA (F x.1))) + _ = 0 at htw_B
      exact add_left_cancel (add_right_cancel (htw_B.trans htw_C.symm))
    rw [h12, sub_self]
  have hb₀_cod : TauCeti.ReducedTensorWords.IsGradedCoderivation ((barIdealGrading eA).shift 1)
      1 b₀ :=
    (isGradedCoderivation_barDiff eA).restrictReduced (barDiff_one eA)
  have hF₀_comul : TauCeti.ReducedTensorWords.deconcatenation R I_A ∘ₗ F₀ =
      TensorProduct.map F₀ F₀ ∘ₗ Coalgebra.kerCounitComul R C := by
    refine LinearMap.ext fun x ↦ ?_
    have hsub := LinearMap.congr_fun (Coalgebra.map_subtype_comp_kerCounitComul R C) x
    have hcom := CoalgHomClass.map_comp_comul_apply F x.1
    rw [TauCeti.TensorWords.comul_eq_deconcatenation] at hcom
    have hproj := congrArg (TensorProduct.map (TauCeti.TensorWords.reducedProjection R I_A)
      (TauCeti.TensorWords.reducedProjection R I_A)) hcom
    rw [← LinearMap.comp_apply (TensorProduct.map _ _) (TauCeti.TensorWords.deconcatenation R _),
      TauCeti.TensorWords.map_reducedProjection_comp_deconcatenation] at hproj
    have hred_com : Coalgebra.comul (R := R) x.1 = Coalgebra.coaugUnit R C ⊗ₜ[R] x.1 +
        x.1 ⊗ₜ[R] Coalgebra.coaugUnit R C +
        TensorProduct.map (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype
          (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype
          (Coalgebra.kerCounitComul R C x) := by
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, Coalgebra.reducedComul_apply] at hsub
      rw [sub_sub] at hsub
      rw [eq_add_of_sub_eq hsub.symm]
      abel
    have hproj_sub :
        TensorProduct.map (TauCeti.TensorWords.reducedProjection R I_A ∘ₗ F.toLinearMap)
          (TauCeti.TensorWords.reducedProjection R I_A ∘ₗ F.toLinearMap)
          (Coalgebra.comul (R := R) x.1) =
        TensorProduct.map F₀ F₀ (Coalgebra.kerCounitComul R C x) := by
      rw [hred_com, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp only [LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass,
        CoalgHom.coe_linearMapOfClass, hF_one, TauCeti.TensorWords.reducedProjection_one,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
        TensorProduct.map_map]
      rfl
    change (TauCeti.ReducedTensorWords.deconcatenation R I_A ∘ₗ
        TauCeti.TensorWords.reducedProjection R I_A) (F x.1) =
      TensorProduct.map F₀ F₀ (Coalgebra.kerCounitComul R C x)
    rw [← hproj, ← hproj_sub, TensorProduct.map_map]
    rfl
  have hD_comul : ∀ x : LinearMap.ker (Coalgebra.counit (R := R) (A := C)),
      TauCeti.ReducedTensorWords.deconcatenation R I_A (D x) =
        (TensorProduct.map D F₀ +
          TensorProduct.map (F₀ ∘ₗ (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).koszulTwist 1)
            D) (Coalgebra.kerCounitComul R C x) := by
    intro x
    have hcod1 := TauCeti.ReducedTensorWords.isGradedCoderivation_iff.mp hb₀_cod
    have hcod2 := (isNonCounitalDGCoalgebra_kerCounit hC.toIsCoaugDGCoalgebra).comul_differential
    have hkt_F₀ : TauCeti.ReducedTensorWords.map (R := R)
          (((barIdealGrading eA).shift 1).koszulTwist 1) ∘ₗ F₀ =
        F₀ ∘ₗ (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).koszulTwist 1 := by
      refine LinearMap.ext fun y ↦ ?_
      have hkt_B := congrArg (TauCeti.TensorWords.reducedProjection R I_A) (hF_twist y.1)
      rw [barGrading, TauCeti.TensorWords.koszulTwist_grading] at hkt_B
      have hk := LinearMap.congr_fun (tensorWords_reducedProjection_comp_map
        (((barIdealGrading eA).shift 1).koszulTwist 1)) (F y.1)
      simp only [LinearMap.comp_apply] at hk
      rw [hk] at hkt_B
      simpa only [F₀, LinearMap.comp_apply, Submodule.coe_subtype, CoalgHom.coe_linearMapOfClass,
        coe_koszulTwist_reducedCoalgebraGrading] using hkt_B
    have h1 : TauCeti.ReducedTensorWords.deconcatenation R I_A (b₀ (F₀ x)) =
        (TensorProduct.map (b₀ ∘ₗ F₀) F₀ +
          TensorProduct.map (F₀ ∘ₗ (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).koszulTwist 1)
            (b₀ ∘ₗ F₀)) (Coalgebra.kerCounitComul R C x) := by
      have h0 := LinearMap.congr_fun hcod1 (F₀ x)
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at h0
      rw [h0, ← LinearMap.comp_apply (TauCeti.ReducedTensorWords.deconcatenation R I_A), hF₀_comul]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_def,
        LinearMap.lTensor_def, TensorProduct.map_map, LinearMap.id_comp, hkt_F₀]
    have h2 : TauCeti.ReducedTensorWords.deconcatenation R I_A
          (F₀ (reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra x)) =
        (TensorProduct.map (F₀ ∘ₗ reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra) F₀ +
          TensorProduct.map (F₀ ∘ₗ (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).koszulTwist 1)
            (F₀ ∘ₗ reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra))
          (Coalgebra.kerCounitComul R C x) := by
      rw [← LinearMap.comp_apply (TauCeti.ReducedTensorWords.deconcatenation R I_A), hF₀_comul,
        LinearMap.comp_apply, ← LinearMap.comp_apply (Coalgebra.kerCounitComul R C), hcod2,
        LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.rTensor_def,
        TensorProduct.map_map, TensorProduct.map_map, LinearMap.comp_id]
      rfl
    change TauCeti.ReducedTensorWords.deconcatenation R I_A
      (b₀ (F₀ x) - F₀ (reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra x)) = _
    rw [map_sub, h1, h2]
    dsimp only [D]
    have hLsub (t : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) ⊗[R]
          LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
        TensorProduct.map (b₀ ∘ₗ F₀ - F₀ ∘ₗ reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra) F₀ t =
          TensorProduct.map (b₀ ∘ₗ F₀) F₀ t -
            TensorProduct.map (F₀ ∘ₗ reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra) F₀ t := by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.sub_apply, TensorProduct.sub_tmul]
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        abel
    have hRsub (t : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) ⊗[R]
          LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
        TensorProduct.map
            (F₀ ∘ₗ (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).koszulTwist 1)
            (b₀ ∘ₗ F₀ - F₀ ∘ₗ reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra) t =
          TensorProduct.map
              (F₀ ∘ₗ (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).koszulTwist 1)
              (b₀ ∘ₗ F₀) t -
            TensorProduct.map
              (F₀ ∘ₗ (reducedCoalgebraGrading hC.toIsCoaugDGCoalgebra).koszulTwist 1)
              (F₀ ∘ₗ reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra) t := by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.sub_apply, TensorProduct.tmul_sub]
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        abel
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hLsub, hRsub]
    abel
  have hD_zero : ∀ m : ℕ, ∀ x ∈ InfinitesimalBialgebra.primFiltration
      (Coalgebra.kerCounitComul R C) m, D x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x hx
      rw [InfinitesimalBialgebra.primFiltration_zero, Submodule.mem_bot] at hx
      subst hx; simp
    | succ m ih =>
      intro x hx
      refine TauCeti.ReducedTensorWords.eq_of_deconcatenation_eq_of_letter_eq R I_A ?_
        (by simpa only [map_zero] using hD_letter x)
      obtain ⟨t, ht⟩ := (InfinitesimalBialgebra.mem_primFiltration_succ_iff _ m x).mp hx
      let P_m := InfinitesimalBialgebra.primFiltration (Coalgebra.kerCounitComul R C) m
      have hD_sub : D ∘ₗ P_m.subtype = 0 := LinearMap.ext fun y ↦ ih y.1 y.2
      rw [hD_comul x, ← ht, LinearMap.add_apply, TensorProduct.map_map, TensorProduct.map_map,
        hD_sub, TensorProduct.map_zero_left, TensorProduct.map_zero_right,
        LinearMap.zero_apply, add_zero, map_zero]
  intro c
  have hsplit : c = Coalgebra.counit (R := R) c • Coalgebra.coaugUnit R C +
      (Coalgebra.coaugProjKer R C c : C) := by simp [Coalgebra.coaugProj_apply]
  conv_lhs =>
    rw [hsplit, map_add, map_smul, hF_one, map_add, map_smul, barDiff_one, smul_zero, zero_add]
  conv_rhs => rw [hsplit, map_add, map_smul, hC.map_coaugUnit, smul_zero, zero_add]
  let x := Coalgebra.coaugProjKer R C c
  obtain ⟨m, hm⟩ := (Coalgebra.isConilpotentCoaugmented_iff R C).mp hC.isConilpotent x.1 x.2
  have hm' : x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.kerCounitComul R C) m :=
    (Coalgebra.mem_primFiltration_kerCounitComul_iff R C m x).mpr hm
  have hDx := congrArg (TauCeti.TensorWords.reducedInclusion R I_A) (hD_zero m x hm')
  simp only [map_zero] at hDx
  have hL : TauCeti.TensorWords.reducedInclusion R I_A (b₀ (F₀ x)) = barDiff eA (F x.1) := by
    change TauCeti.TensorWords.reducedInclusion R I_A
      (b₀ (TauCeti.TensorWords.reducedProjection R I_A (F x.1))) = barDiff eA (F x.1)
    rw [← hred_b (F x.1)]
    have h_diff := TauCeti.TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit R
      I_A (barDiff eA (F x.1))
    have hc0 : TauCeti.TensorWords.counit R I_A (barDiff eA (F x.1)) = 0 :=
      (isGradedCoderivation_barDiff eA).counit_apply _
    simpa only [hc0, map_zero, add_zero] using h_diff
  have hR : TauCeti.TensorWords.reducedInclusion R I_A
      (F₀ (reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra x)) = F (dC x.1) := by
    simpa only [coe_reducedCoalgebraDiff_apply] using
      hred_F (reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra x)
  change TauCeti.TensorWords.reducedInclusion R I_A
    (b₀ (F₀ x) - F₀ (reducedCoalgebraDiff hC.toIsCoaugDGCoalgebra x)) = 0 at hDx
  rw [map_sub, hL, hR] at hDx
  exact sub_eq_zero.mp hDx

private def barToTwisting {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (F : CoaugDGCoalgHom (GC := G) (dC := dC) (GD := barGrading eA) (dD := barDiff eA)) :
    {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ} :=
  ⟨universalBarTwisting eA ∘ₗ (F : C →ₗ[R] BarCarrier eA),
    { isHomogeneous := by
        simpa only [zero_add] using
          (isAugmentedTwistingMorphism_universalBarTwisting eA).isHomogeneous.comp F.isHomogeneous
      map_coaugUnit := by
        rw [LinearMap.comp_apply, LinearMap.coe_ofClass, F.map_coaugUnit]
        exact (isAugmentedTwistingMorphism_universalBarTwisting eA).map_coaugUnit
      equation c := by
        have htw := (isAugmentedTwistingMorphism_universalBarTwisting eA).equation (F c)
        have hcom := CoalgHomClass.map_comp_comul_apply F c
        rw [← hcom, TensorProduct.map_map] at htw
        have hkt : ((universalBarTwisting eA ∘ₗ (barGrading eA).koszulTwist 1) ∘ₗ
            (F : C →ₗ[R] BarCarrier eA)) =
            ((universalBarTwisting eA ∘ₗ (F : C →ₗ[R] BarCarrier eA)) ∘ₗ G.koszulTwist 1) :=
          LinearMap.ext fun y ↦
            congrArg (universalBarTwisting eA)
              (by simpa only [LinearMap.coe_ofClass] using F.map_koszulTwist 1 y)
        rw [F.map_d, hkt] at htw
        exact htw
      mem_augmentationIdeal c := by
        rw [LinearMap.comp_apply, LinearMap.coe_ofClass]
        exact (isAugmentedTwistingMorphism_universalBarTwisting eA).mem_augmentationIdeal (F c) }⟩

private def barLift (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (τ : {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ}) :
    CoaugDGCoalgHom (GC := G) (dC := dC) (GD := barGrading eA) (dD := barDiff eA) where
  toCoalgHom := TensorWords.cofreeCoalgHom hC.isConilpotent (barLiftLetterMap eA τ.2)
  preservesCoaug' := TensorWords.preservesCoaug_cofreeCoalgHom hC.isConilpotent _
  map_mem' hc := barLift_isHomogeneous hC eA τ.2 hc
  map_d' := barLift_map_d hC eA τ.2

private theorem barLift_toCoalgHom (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (τ : {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ}) :
    (barLift hC eA τ).toCoalgHom =
      TensorWords.cofreeCoalgHom hC.isConilpotent (barLiftLetterMap eA τ.2) :=
  rfl

private theorem barLift_apply (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (τ : {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ}) (c : C) :
    barLift hC eA τ c =
      TensorWords.cofreeCoalgHom hC.isConilpotent (barLiftLetterMap eA τ.2) c :=
  rfl

/-- **Bar universal property**: morphisms of coaugmented DG coalgebras `C → B(A)` correspond
bijectively to augmented twisting morphisms `C →ₗ[R] A`. -/
def barUniversalEquiv (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    CoaugDGCoalgHom (GC := G) (dC := dC) (GD := barGrading eA) (dD := barDiff eA) ≃
      {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ} where
  toFun := barToTwisting eA
  invFun := barLift hC eA
  left_inv F := by
    apply CoaugDGCoalgHom.toCoalgHom_injective
    rw [barLift_toCoalgHom]
    refine TensorWords.coalgHom_eq_of_letter_comp_eq hC.isConilpotent
      (TensorWords.preservesCoaug_cofreeCoalgHom hC.isConilpotent _) F.preservesCoaug ?_
    refine LinearMap.ext fun c ↦ ?_
    have hsplit : c = Coalgebra.counit (R := R) c • Coalgebra.coaugUnit R C +
        (Coalgebra.coaugProjKer R C c : C) := by simp [Coalgebra.coaugProj_apply]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    simp only [LinearMap.comp_apply, map_add, map_smul, CoalgHom.coe_linearMapOfClass]
    have hpres := TensorWords.preservesCoaug_cofreeCoalgHom hC.isConilpotent
      (barLiftLetterMap eA (barToTwisting eA F).2)
    have h1L : TauCeti.TensorWords.letter R eA.augmentationIdeal.toSubmodule
        (TensorWords.cofreeCoalgHom hC.isConilpotent
          (barLiftLetterMap eA (barToTwisting eA F).2) (Coalgebra.coaugUnit R C)) = 0 := by
      rw [TensorWords.preservesCoaug_tensorWords_iff.mp hpres, TauCeti.TensorWords.letter_one]
    have h1R : TauCeti.TensorWords.letter R eA.augmentationIdeal.toSubmodule
        (F.toCoalgHom (Coalgebra.coaugUnit R C)) = 0 := by
      change TauCeti.TensorWords.letter R _ (F (Coalgebra.coaugUnit R C)) = 0
      rw [F.map_coaugUnit, TauCeti.TensorWords.coaugUnit_eq_one, TauCeti.TensorWords.letter_one]
    rw [h1L, h1R, smul_zero, zero_add, zero_add]
    let x := Coalgebra.coaugProjKer R C c
    have hlet := LinearMap.congr_fun
      (TensorWords.letter_comp_cofreeCoalgHom_subtype hC.isConilpotent
        (barLiftLetterMap eA (barToTwisting eA F).2)) x
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, CoalgHom.coe_linearMapOfClass] at hlet
    change TauCeti.TensorWords.letter R eA.augmentationIdeal.toSubmodule
      (TensorWords.cofreeCoalgHom hC.isConilpotent
        (barLiftLetterMap eA (barToTwisting eA F).2) x.1) = _
    rw [hlet]
    apply Subtype.ext
    rw [barLiftLetterMap, LinearMap.codRestrict_apply]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, barToTwisting,
      universalBarTwisting_apply, LinearMap.coe_ofClass]
    exact (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist_koszulTwist 1 _
  right_inv τ := Subtype.ext <| LinearMap.ext fun c ↦ by
    have hsplit : c = Coalgebra.counit (R := R) c • Coalgebra.coaugUnit R C +
        (Coalgebra.coaugProjKer R C c : C) := by simp [Coalgebra.coaugProj_apply]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    simp only [barToTwisting, LinearMap.comp_apply, map_add, map_smul, τ.2.map_coaugUnit,
      smul_zero, zero_add, LinearMap.coe_ofClass, barLift_apply]
    have h1 : universalBarTwisting eA
        (TensorWords.cofreeCoalgHom hC.isConilpotent (barLiftLetterMap eA τ.2)
          (Coalgebra.coaugUnit R C)) = 0 := by
      have hpres := TensorWords.preservesCoaug_cofreeCoalgHom hC.isConilpotent
        (barLiftLetterMap eA τ.2)
      rw [TensorWords.preservesCoaug_tensorWords_iff.mp hpres, universalBarTwisting_apply,
        TauCeti.TensorWords.letter_one, Submodule.coe_zero, map_zero]
    rw [h1, smul_zero, zero_add]
    let x := Coalgebra.coaugProjKer R C c
    have hlet := LinearMap.congr_fun
      (TensorWords.letter_comp_cofreeCoalgHom_subtype hC.isConilpotent (barLiftLetterMap eA τ.2)) x
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, CoalgHom.coe_linearMapOfClass] at hlet
    rw [universalBarTwisting_apply, hlet]
    exact (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist_koszulTwist 1 (τ.1 x.1)

@[simp] theorem barUniversalEquiv_apply (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (F : CoaugDGCoalgHom (GC := G) (dC := dC) (GD := barGrading eA) (dD := barDiff eA)) :
    (barUniversalEquiv hC eA F).val = universalBarTwisting eA ∘ₗ (F : C →ₗ[R] BarCarrier eA) := by
  simp [barUniversalEquiv, barToTwisting]

@[simp] theorem letter_comp_barUniversalEquiv_symm (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (τ : {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ}) (c : C) :
    universalBarTwisting eA (((barUniversalEquiv hC eA).symm τ) c) = τ.1 c := by
  have h := LinearMap.congr_fun
    (congrArg Subtype.val ((barUniversalEquiv hC eA).apply_symm_apply τ)) c
  rwa [barUniversalEquiv_apply] at h

/-- **Fundamental Bar--Cobar Adjunction**: for a conilpotent coaugmented DG coalgebra `C` and an
augmented DG algebra `A`, augmented DG algebra morphisms `Ω C → A` are in natural bijection with
coaugmented DG coalgebra morphisms `C → B(A)`. -/
def barCobarAdjunctionEquiv (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    {φ : TauCeti.DGAlgHom (cobarDGA hC.toIsCoaugDGCoalgebra) hA //
      eA.comp φ = cobarAug hC.toIsCoaugDGCoalgebra} ≃
    CoaugDGCoalgHom (GC := G) (dC := dC) (GD := barGrading eA) (dD := barDiff eA) :=
  (cobarUniversalEquiv hC.toIsCoaugDGCoalgebra eA).trans (barUniversalEquiv hC eA).symm

@[simp] theorem barCobarAdjunctionEquiv_apply_twisting (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (φ : {φ : TauCeti.DGAlgHom (cobarDGA hC.toIsCoaugDGCoalgebra) hA //
      eA.comp φ = cobarAug hC.toIsCoaugDGCoalgebra}) (c : C) :
    universalBarTwisting eA (barCobarAdjunctionEquiv hC eA φ c) =
      -φ.val (TensorAlgebra.ι R (Coalgebra.coaugProjKer R C c)) := by
  rw [barCobarAdjunctionEquiv, Equiv.trans_apply, letter_comp_barUniversalEquiv_symm,
    cobarUniversalEquiv_apply]

@[simp] theorem barCobarAdjunctionEquiv_symm_ι (hC : IsConilpotentCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (F : CoaugDGCoalgHom (GC := G) (dC := dC) (GD := barGrading eA) (dD := barDiff eA))
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    ((barCobarAdjunctionEquiv hC eA).symm F).val (TensorAlgebra.ι R x) =
      -universalBarTwisting eA (F x.1) := by
  rw [barCobarAdjunctionEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, cobarUniversalEquiv_symm_ι,
    barUniversalEquiv_apply]
  rfl

/-- The **Bar--Cobar unit** `η_C : C → B(Ω C)` for a conilpotent coaugmented DG coalgebra `C`. -/
def barCobarUnit (hC : IsConilpotentCoaugDGCoalgebra G dC) :
    CoaugDGCoalgHom (GC := G) (dC := dC)
      (GD := barGrading (cobarAug hC.toIsCoaugDGCoalgebra))
      (dD := barDiff (cobarAug hC.toIsCoaugDGCoalgebra)) :=
  barCobarAdjunctionEquiv hC (cobarAug hC.toIsCoaugDGCoalgebra)
    ⟨TauCeti.DGAlgHom.id (cobarDGA hC.toIsCoaugDGCoalgebra), TauCeti.DGAlgHom.comp_id _⟩

@[simp] theorem universalBarTwisting_comp_barCobarUnit
    (hC : IsConilpotentCoaugDGCoalgebra G dC) (c : C) :
    universalBarTwisting (cobarAug hC.toIsCoaugDGCoalgebra) (barCobarUnit hC c) =
      -TensorAlgebra.ι R (Coalgebra.coaugProjKer R C c) := by
  rw [barCobarUnit, barCobarAdjunctionEquiv_apply_twisting, TauCeti.DGAlgHom.id_apply]

/-- The **Bar--Cobar counit** `ε_A : Ω(B A) → A` for an augmented DG algebra `A`. -/
def barCobarCounit {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    TauCeti.DGAlgHom (cobarDGA (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra) hA :=
  ((cobarUniversalEquiv (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra eA).symm
    ⟨universalBarTwisting eA, isAugmentedTwistingMorphism_universalBarTwisting eA⟩).val

@[simp] theorem barCobarCounit_aug {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA) :
    eA.comp (barCobarCounit eA) =
      cobarAug (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra :=
  ((cobarUniversalEquiv (isConilpotentCoaugDGCoalgebra_bar eA).toIsCoaugDGCoalgebra eA).symm
    ⟨universalBarTwisting eA, isAugmentedTwistingMorphism_universalBarTwisting eA⟩).property

/-- Evaluating the Bar--Cobar counit on a generator `ι x` equals `-universalBarTwisting eA x.1`. -/
theorem barCobarCounit_ι {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA)
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := BarCarrier eA))) :
    barCobarCounit eA (TensorAlgebra.ι R x) = -universalBarTwisting eA x.1 := by
  rw [barCobarCounit, cobarUniversalEquiv_symm_ι]

end UniversalProperties

end PaperLib.BarCobar

end
