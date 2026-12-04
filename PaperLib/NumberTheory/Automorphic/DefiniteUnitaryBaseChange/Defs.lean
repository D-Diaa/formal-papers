/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SatakeMultiplicity
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.Topology.Algebra.Module.ModuleTopology

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Definite Unitary Automorphic Representations

Building on `PaperLib.NumberTheory.Automorphic.SatakeMultiplicity` and
`PaperLib.NumberTheory.ModularForms.UnitaryGroup`, this module provides the standalone algebraic,
analytic, and adelic foundations for definite unitary groups over CM number fields $E / E^+$:

1. **Single-place adelic matrix and unitary lifts**: `matLiftOfNonUnitalU`,
   `glOfNonUnitalRingHomU`, `finitePlaceNonUnitalHomU`, `infinitePlaceNonUnitalHomU`,
   `tensorNonUnitalLiftAux`, `unitaryLiftOfAbstractConj`, `unitaryLiftOfCMLinear`,
   `uOfAdicCompletion`, `uOfCompletion`, and `cmRatToAdelicU`.
2. **Split-place unitary isomorphism and regular $C$-algebraic weights**:
   `uHermSwapProdMulEquiv`, `IsRegularCAlgebraicWeight`, `isRegularCAlgebraicWeight_iff`,
   `borelDiagUnit`, `borelWeightChar`, `borelWeightChar_one_zero`,
   `IsRegularAlgebraicCuspidalOfWeight`, and `isRegularAlgebraicCuspidalOfWeight_iff`.
3. **CM prime conjugation, Hermitian forms, and definite unitary automorphic representations**:
   `conjPrime`, `mem_asIdeal_conjPrime_iff`, `conjPrime_conjPrime`, `cmTensorStarRing`,
   `cmUnitaryGroup`, `cmUnitaryMap`, `IsTotallyDefiniteHermitianMatrix`,
   `isTotallyDefiniteHermitianMatrix_iff`, `glOfDetIsUnit`, and `IsDefiniteUnitaryAutomorphicRep`.
4. **Standard-axiom rank-one base case and hypothesis-sharpness witnesses**:
   `isDefiniteUnitaryAutomorphicRep_one`, `exists_hermitian_det_unit_not_totallyDefinite`, and
   `exists_antitone_weight_not_regularCAlgebraic`.

## Main declarations

- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.uHermSwapProdMulEquiv`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.IsRegularCAlgebraicWeight`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.borelWeightChar`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.conjPrime`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.cmTensorStarRing`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.cmUnitaryGroup`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.cmUnitaryMap`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.uOfAdicCompletion`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.uOfCompletion`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.IsTotallyDefiniteHermitianMatrix`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.IsRegularAlgebraicCuspidalOfWeight`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.IsDefiniteUnitaryAutomorphicRep`
- `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.isDefiniteUnitaryAutomorphicRep_one`
- `exists_hermitian_det_unit_not_totallyDefinite`
- `exists_antitone_weight_not_regularCAlgebraic`
-/

public noncomputable section

open AutomorphicForm Complex IsDedekindDomain Matrix NumberField Polynomial
open PaperLib.AutomorphicForm
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField RestrictedProduct
open scoped TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Non-Unital Matrix Lifts and Single-Place Adelic Homomorphisms -/

section NonUnitalLifts

/-- Lift a matrix $M \in M_n(R)$ along a non-unital ring homomorphism $e : R \to_{\mathrm{nu}} S$
via $M \mapsto I_n + e(M - I_n)$. -/
@[expose]
def matLiftOfNonUnitalU (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) S :=
  1 + (M - 1).map e

/-- `matLiftOfNonUnitalU` sends the identity matrix to the identity matrix. -/
@[simp]
lemma matLiftOfNonUnitalU_one (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) :
    matLiftOfNonUnitalU n e 1 = 1 := by
  ext i j
  simp [matLiftOfNonUnitalU]

/-- `matLiftOfNonUnitalU` is multiplicative on $M_n(R)$. -/
lemma matLiftOfNonUnitalU_mul (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) (A B : Matrix (Fin n) (Fin n) R) :
    matLiftOfNonUnitalU n e (A * B) =
      matLiftOfNonUnitalU n e A * matLiftOfNonUnitalU n e B := by
  have hId : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by
    noncomm_ring
  have hId' : (1 + (A - 1).map e) * (1 + (B - 1).map e) =
      1 + ((A - 1).map e * (B - 1).map e + (A - 1).map e + (B - 1).map e) := by
    noncomm_ring
  rw [matLiftOfNonUnitalU, matLiftOfNonUnitalU, matLiftOfNonUnitalU, hId']
  congr 1
  ext i j
  rw [hId, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add, map_add]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

/-- Group homomorphism $\mathrm{GL}_n(R) \to \mathrm{GL}_n(S)$ induced by a non-unital ring
homomorphism $e : R \to_{\mathrm{nu}} S$ via `matLiftOfNonUnitalU`. -/
@[expose]
def glOfNonUnitalRingHomU (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) : GL (Fin n) R →* GL (Fin n) S where
  toFun g :=
    { val := matLiftOfNonUnitalU n e g.val
      inv := matLiftOfNonUnitalU n e (g⁻¹).val
      val_inv := by
        rw [← matLiftOfNonUnitalU_mul, Units.mul_inv, matLiftOfNonUnitalU_one]
      inv_val := by
        rw [← matLiftOfNonUnitalU_mul, Units.inv_mul, matLiftOfNonUnitalU_one] }
  map_one' := by
    apply Units.ext
    exact matLiftOfNonUnitalU_one n e
  map_mul' g h := by
    apply Units.ext
    exact matLiftOfNonUnitalU_mul n e g.val h.val

/-- Coordinate evaluation of `AdeleRing.ofAdicCompletion` at the same finite place `v`. -/
lemma snd_ofAdic_apply_sameU (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v y).2 v = y := by
  change (@RestrictedProduct.mulSingle _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v y) v = y
  exact @RestrictedProduct.mulSingle_eq_same _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v y

/-- Coordinate evaluation of `AdeleRing.ofAdicCompletion` at a distinct finite place `w ≠ v`. -/
lemma snd_ofAdic_apply_of_neU (F : Type*) [Field F] [NumberField F]
    {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v) (y : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v y).2 w = 1 := by
  change (@RestrictedProduct.mulSingle _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v y) w = 1
  exact @RestrictedProduct.mulSingle_eq_of_ne _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v w y hw

/-- Finite coordinate at `v` of the non-unital embedding `x ↦ ofAdicCompletion v (x + 1) - 1`. -/
lemma snd_ofAdic_sub_one_selfU (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 v = x := by
  change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1)).2 v - 1 = x
  rw [snd_ofAdic_apply_sameU, add_sub_cancel_right]

/-- Finite coordinate at `w ≠ v` of `x ↦ ofAdicCompletion v (x + 1) - 1` vanishes. -/
lemma snd_ofAdic_sub_one_of_neU (F : Type*) [Field F] [NumberField F]
    {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 w = 0 := by
  change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1)).2 w - 1 = 0
  rw [snd_ofAdic_apply_of_neU F hw, sub_self]

/-- Infinite component of `x ↦ ofAdicCompletion v (x + 1) - 1` vanishes. -/
lemma fst_ofAdic_sub_oneU (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).1 = 0 := by
  change (1 : InfiniteAdeleRing F) - 1 = 0
  exact sub_self 1

/-- Non-unital ring homomorphism embedding the finite completion $F_v$ into $\mathbb{A}_F$ at the
single coordinate $v$. -/
@[expose]
def finitePlaceNonUnitalHomU (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletion F →ₙ+* AdeleRing (𝓞 F) F where
  toFun x := AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1
  map_mul' x y := by
    refine Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x * y + 1) - 1).1 =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).1 *
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).1
      rw [fst_ofAdic_sub_oneU, fst_ofAdic_sub_oneU, fst_ofAdic_sub_oneU, mul_zero]
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x * y + 1) - 1).2 w =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 w *
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).2 w
      by_cases hw : w = v
      · subst hw
        rw [snd_ofAdic_sub_one_selfU, snd_ofAdic_sub_one_selfU, snd_ofAdic_sub_one_selfU]
      · rw [snd_ofAdic_sub_one_of_neU F hw, snd_ofAdic_sub_one_of_neU F hw,
          snd_ofAdic_sub_one_of_neU F hw, mul_zero]
  map_zero' := by
    refine Prod.ext (fst_ofAdic_sub_oneU F v 0) (FiniteAdeleRing.ext F fun w ↦ ?_)
    change (AdeleRing.ofAdicCompletion (𝓞 F) F v (0 + 1) - 1).2 w = 0
    by_cases hw : w = v
    · subst hw
      exact snd_ofAdic_sub_one_selfU F w 0
    · exact snd_ofAdic_sub_one_of_neU F hw 0
  map_add' x y := by
    refine Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + y + 1) - 1).1 =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).1 +
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).1
      rw [fst_ofAdic_sub_oneU, fst_ofAdic_sub_oneU, fst_ofAdic_sub_oneU, add_zero]
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + y + 1) - 1).2 w =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 w +
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).2 w
      by_cases hw : w = v
      · subst hw
        rw [snd_ofAdic_sub_one_selfU, snd_ofAdic_sub_one_selfU, snd_ofAdic_sub_one_selfU]
      · rw [snd_ofAdic_sub_one_of_neU F hw, snd_ofAdic_sub_one_of_neU F hw,
          snd_ofAdic_sub_one_of_neU F hw, add_zero]

/-- Coordinate evaluation of `AdeleRing.ofCompletion` at the same infinite place `w`. -/
lemma fst_ofComp_apply_sameU (F : Type*) [Field F] [NumberField F]
    (w : InfinitePlace F) (y : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w y).1 w = y := by
  classical
  change (InfiniteAdeleRing.ofCompletion w y) w = y
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same]

/-- Coordinate evaluation of `AdeleRing.ofCompletion` at a distinct infinite place `w' ≠ w`. -/
lemma fst_ofComp_apply_of_neU (F : Type*) [Field F] [NumberField F]
    {w w' : InfinitePlace F} (hw : w' ≠ w) (y : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w y).1 w' = 1 := by
  classical
  change (InfiniteAdeleRing.ofCompletion w y) w' = 1
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_of_ne hw]

/-- Infinite coordinate at `w` of `x ↦ ofCompletion w (x + 1) - 1`. -/
lemma fst_ofComp_sub_one_selfU (F : Type*) [Field F] [NumberField F]
    (w : InfinitePlace F) (x : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).1 w = x := by
  change (AdeleRing.ofCompletion (𝓞 F) F w (x + 1)).1 w - 1 = x
  rw [fst_ofComp_apply_sameU, add_sub_cancel_right]

/-- Infinite coordinate at `w' ≠ w` of `x ↦ ofCompletion w (x + 1) - 1` vanishes. -/
lemma fst_ofComp_sub_one_of_neU (F : Type*) [Field F] [NumberField F]
    {w w' : InfinitePlace F} (hw : w' ≠ w) (x : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).1 w' = 0 := by
  change (AdeleRing.ofCompletion (𝓞 F) F w (x + 1)).1 w' - 1 = 0
  rw [fst_ofComp_apply_of_neU F hw, sub_self]

/-- Finite component of `x ↦ ofCompletion w (x + 1) - 1` vanishes. -/
lemma snd_ofComp_sub_oneU (F : Type*) [Field F] [NumberField F]
    (w : InfinitePlace F) (x : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).2 = 0 := by
  change (1 : FiniteAdeleRing (𝓞 F) F) - 1 = 0
  exact sub_self 1

/-- Non-unital ring homomorphism embedding the archimedean completion $F_w$ into $\mathbb{A}_F$ at
the single coordinate $w$. -/
@[expose]
def infinitePlaceNonUnitalHomU (F : Type*) [Field F] [NumberField F]
    (w : InfinitePlace F) :
    w.Completion →ₙ+* AdeleRing (𝓞 F) F where
  toFun x := AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1
  map_mul' x y := by
    refine Prod.ext (funext fun w' ↦ ?_) ?_
    · change (AdeleRing.ofCompletion (𝓞 F) F w (x * y + 1) - 1).1 w' =
        (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).1 w' *
          (AdeleRing.ofCompletion (𝓞 F) F w (y + 1) - 1).1 w'
      by_cases hw : w' = w
      · subst hw
        rw [fst_ofComp_sub_one_selfU, fst_ofComp_sub_one_selfU, fst_ofComp_sub_one_selfU]
      · rw [fst_ofComp_sub_one_of_neU F hw, fst_ofComp_sub_one_of_neU F hw,
          fst_ofComp_sub_one_of_neU F hw, mul_zero]
    · change (AdeleRing.ofCompletion (𝓞 F) F w (x * y + 1) - 1).2 =
        (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).2 *
          (AdeleRing.ofCompletion (𝓞 F) F w (y + 1) - 1).2
      rw [snd_ofComp_sub_oneU, snd_ofComp_sub_oneU, snd_ofComp_sub_oneU, mul_zero]
  map_zero' := by
    refine Prod.ext (funext fun w' ↦ ?_) (snd_ofComp_sub_oneU F w 0)
    change (AdeleRing.ofCompletion (𝓞 F) F w (0 + 1) - 1).1 w' = 0
    by_cases hw : w' = w
    · subst hw
      exact fst_ofComp_sub_one_selfU F w' 0
    · exact fst_ofComp_sub_one_of_neU F hw 0
  map_add' x y := by
    refine Prod.ext (funext fun w' ↦ ?_) ?_
    · change (AdeleRing.ofCompletion (𝓞 F) F w (x + y + 1) - 1).1 w' =
        (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).1 w' +
          (AdeleRing.ofCompletion (𝓞 F) F w (y + 1) - 1).1 w'
      by_cases hw : w' = w
      · subst hw
        rw [fst_ofComp_sub_one_selfU, fst_ofComp_sub_one_selfU, fst_ofComp_sub_one_selfU]
      · rw [fst_ofComp_sub_one_of_neU F hw, fst_ofComp_sub_one_of_neU F hw,
          fst_ofComp_sub_one_of_neU F hw, add_zero]
    · change (AdeleRing.ofCompletion (𝓞 F) F w (x + y + 1) - 1).2 =
        (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).2 +
          (AdeleRing.ofCompletion (𝓞 F) F w (y + 1) - 1).2
      rw [snd_ofComp_sub_oneU, snd_ofComp_sub_oneU, snd_ofComp_sub_oneU, add_zero]

end NonUnitalLifts

/-! ### 2. Split-Place Unitary Isomorphism and Regular $C$-Algebraic Weights -/

section SplitCompanion

/-- Matrix transpose on $\mathrm{GL}_n(R)$ over a commutative ring $R$. -/
@[expose]
def transposeGLAux {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) : GL (Fin n) R where
  val := g.valᵀ
  inv := (g⁻¹ : GL (Fin n) R).valᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Split-place unitary companion element $J_1^{\mathsf{T}} g_1^{-\mathsf{T}} J_1^{-\mathsf{T}} \in
\mathrm{GL}_n(R)$. -/
@[expose]
def hermCompanionGL {n : ℕ} {R : Type*} [CommRing R]
    (J₁ g₁ : GL (Fin n) R) : GL (Fin n) R :=
  transposeGLAux J₁ * transposeGLAux g₁⁻¹ * transposeGLAux J₁⁻¹

private lemma hermCompanion_unitary {n : ℕ} {R : Type*} [CommRing R]
    (J₁ g₁ : GL (Fin n) R) :
    UnitarySimilitude.IsUnitarySimilitude
      (UnitarySimilitude.SwapProd.pairMatrix J₁.val J₁.valᵀ)
      (UnitarySimilitude.SwapProd.pairGL g₁ (hermCompanionGL J₁ g₁)).val 1 := by
  rw [UnitarySimilitude.isUnitarySimilitude_iff, one_smul,
    UnitarySimilitude.SwapProd.coe_pairGL, UnitarySimilitude.SwapProd.pairMatrix_mul,
    UnitarySimilitude.SwapProd.conjTranspose_pairMatrix,
    UnitarySimilitude.SwapProd.pairMatrix_mul]
  have hval : (hermCompanionGL J₁ g₁ : Matrix (Fin n) (Fin n) R) =
      J₁.valᵀ * (g₁⁻¹ : GL (Fin n) R).valᵀ * (J₁⁻¹ : GL (Fin n) R).valᵀ := rfl
  have h1 : g₁.val * J₁.val * (hermCompanionGL J₁ g₁).valᵀ = J₁.val := by
    rw [hval, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    simp [Matrix.mul_assoc]
  have hJJ : (J₁⁻¹ : GL (Fin n) R).valᵀ * J₁.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hgg : (g₁⁻¹ : GL (Fin n) R).valᵀ * g₁.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have h2 : (hermCompanionGL J₁ g₁).val * J₁.valᵀ * g₁.valᵀ = J₁.valᵀ := by
    rw [hval]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (J₁⁻¹ : GL (Fin n) R).valᵀ, hJJ, Matrix.one_mul, hgg, Matrix.mul_one]
  rw [h1, h2]

private lemma snd_eq_hermCompanionGL_of_unitary {n : ℕ} {R : Type*} [CommRing R]
    (J₁ g₁ g₂ : GL (Fin n) R)
    (h : UnitarySimilitude.IsUnitarySimilitude
      (UnitarySimilitude.SwapProd.pairMatrix J₁.val J₁.valᵀ)
      (UnitarySimilitude.SwapProd.pairGL g₁ g₂).val 1) :
    g₂ = hermCompanionGL J₁ g₁ := by
  rw [UnitarySimilitude.isUnitarySimilitude_iff, one_smul,
    UnitarySimilitude.SwapProd.coe_pairGL, UnitarySimilitude.SwapProd.pairMatrix_mul,
    UnitarySimilitude.SwapProd.conjTranspose_pairMatrix,
    UnitarySimilitude.SwapProd.pairMatrix_mul] at h
  have hfst : g₁.val * J₁.val * g₂.valᵀ = J₁.val := by
    simpa only [UnitarySimilitude.SwapProd.map_fstRingHom_pairMatrix] using
      congrArg (fun M ↦ M.map (UnitarySimilitude.SwapProd.fstRingHom (R := R))) h
  have hg2T : g₂.valᵀ = (J₁⁻¹ : GL (Fin n) R).val * (g₁⁻¹ : GL (Fin n) R).val * J₁.val := by
    have hmul := congrArg (fun M ↦ (J₁⁻¹ : GL (Fin n) R).val * (g₁⁻¹ : GL (Fin n) R).val * M) hfst
    simpa [Matrix.mul_assoc] using hmul
  apply Units.ext
  rw [← Matrix.transpose_transpose g₂.val, hg2T, Matrix.transpose_mul, Matrix.transpose_mul,
    ← Matrix.mul_assoc]
  rfl

/-- Split-place group isomorphism $\mathrm{U}(J_1, J_1^{\mathsf{T}}) \simeq_* \mathrm{GL}_n(R)$
for a Hermitian form over `UnitarySimilitude.SwapProd R`. -/
@[expose]
def uHermSwapProdMulEquiv {n : ℕ} {R : Type*} [CommRing R] (J₁ : GL (Fin n) R) :
    UnitarySimilitude.U (UnitarySimilitude.SwapProd.pairMatrix J₁.val J₁.valᵀ) ≃*
      GL (Fin n) R where
  toFun g :=
    Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) g.1
  invFun g₁ :=
    ⟨UnitarySimilitude.SwapProd.pairGL g₁ (hermCompanionGL J₁ g₁),
      UnitarySimilitude.mem_U_iff.mpr
        (by simpa [UnitarySimilitude.isUnitarySimilitude_iff] using hermCompanion_unitary J₁ g₁)⟩
  left_inv g := Subtype.ext <| by
    set g₁ := Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R)) g.1
    set g₂ := Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.sndRingHom (R := R)) g.1
    have hg_pair : g.1 = UnitarySimilitude.SwapProd.pairGL g₁ g₂ := by
      apply Units.ext
      rw [UnitarySimilitude.SwapProd.coe_pairGL]
      refine Matrix.ext fun i j ↦ ?_
      refine UnitarySimilitude.SwapProd.ext ?_ ?_
      · rw [UnitarySimilitude.SwapProd.fst_pairMatrix]
        exact (UnitarySimilitude.SwapProd.fstRingHom_apply (g.1.val i j)).symm
      · rw [UnitarySimilitude.SwapProd.snd_pairMatrix]
        exact (UnitarySimilitude.SwapProd.sndRingHom_apply (g.1.val i j)).symm
    have hsim : UnitarySimilitude.IsUnitarySimilitude
        (UnitarySimilitude.SwapProd.pairMatrix J₁.val J₁.valᵀ)
        (UnitarySimilitude.SwapProd.pairGL g₁ g₂).val 1 := by
      rw [UnitarySimilitude.isUnitarySimilitude_iff, one_smul, ← hg_pair]
      exact UnitarySimilitude.mem_U_iff.mp g.2
    rw [snd_eq_hermCompanionGL_of_unitary J₁ g₁ g₂ hsim] at hg_pair
    exact hg_pair.symm
  right_inv g₁ := UnitarySimilitude.SwapProd.map_fstRingHom_pairGL g₁ _
  map_mul' a b :=
    map_mul (Matrix.GeneralLinearGroup.map (UnitarySimilitude.SwapProd.fstRingHom (R := R))) a.1 b.1

end SplitCompanion

section RegularWeight

/-- Regular $C$-algebraic conjugate-self-dual weight tuple $a : (E \to+* \mathbb{C}) \to
\mathrm{Fin}\,n \to \mathbb{Z}$ (`Antitone (a τ)` and pure conjugate-self-dual symmetry
$a_{\bar{\tau}}(n - 1 - k) + a_\tau(k) = 0$). -/
@[expose]
def IsRegularCAlgebraicWeight {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) : Prop :=
  (∀ τ : E →+* ℂ, Antitone (a τ)) ∧
  ∀ (τ : E →+* ℂ) (k : Fin n),
    a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0

/-- Equivalence unfolding `IsRegularCAlgebraicWeight`. -/
theorem isRegularCAlgebraicWeight_iff {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    IsRegularCAlgebraicWeight a ↔
      (∀ τ : E →+* ℂ, Antitone (a τ)) ∧
      ∀ (τ : E →+* ℂ) (k : Fin n),
        a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0 := by
  rfl

/-- Diagonal entry of a product of upper-triangular matrices equals the product of diagonal
entries. -/
lemma upperTri_diag_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, j < i → A i j = 0)
    (hB : ∀ i j : Fin n, j < i → B i j = 0)
    (k : Fin n) :
    (A * B) k k = A k k * B k k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro m _ hmk
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · rw [hA k m hlt, zero_mul]
    · rw [hB m k hgt, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Projection of an upper-triangular Borel matrix $b \in B_n(R)$ onto its $k$-th diagonal unit
$b_{k, k} \in R^\times$. -/
@[expose]
def borelDiagUnit {n : ℕ} {R : Type*} [CommRing R] (k : Fin n) :
    blockParabolicSubgroup ⟨n, id⟩ R →* Rˣ where
  toFun b :=
    { val := b.1.val k k
      inv := (b.1⁻¹).val k k
      val_inv := by
        have hm := upperTri_diag_mul b.2.1 b.2.2 k
        rw [Units.mul_inv, Matrix.one_apply_eq] at hm
        exact hm.symm
      inv_val := by
        have hm := upperTri_diag_mul b.2.2 b.2.1 k
        rw [Units.inv_mul, Matrix.one_apply_eq] at hm
        exact hm.symm }
  map_one' := by
    apply Units.ext
    exact Matrix.one_apply_eq k
  map_mul' a b := by
    apply Units.ext
    exact upperTri_diag_mul a.2.1 b.2.1 k

/-- Normalized Borel induction character $\chi_{a, \tau}^{\mathrm{norm}} : B_n(\mathbb{C}) \to
\mathbb{C}^\times$ (incorporating the unitary half-modulus $\delta_{B_n(\mathbb{C})}^{1/2}(b) =
\prod_k \|b_{k,k}\|^{n - 1 - 2k}$), sending $b$ to
$\prod_{k : \mathrm{Fin}\,n} b_{k,k}^{-a_\tau(k)} \overline{b_{k,k}}^{a_\tau(k) + n - 1 - 2k}$. -/
@[expose]
def borelWeightChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    blockParabolicSubgroup ⟨n, id⟩ ℂ →* ℂˣ where
  toFun b :=
    ∏ k : Fin n,
      (borelDiagUnit k b) ^ (-a τ k) *
        (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit k b)) ^
          (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ)))
  map_one' := by
    simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_mul, mul_zpow, map_mul, mul_zpow]
    simp only [mul_assoc, mul_left_comm]

/-- In rank $n = 1$ with zero weight, `borelWeightChar` is the trivial character. -/
@[simp, grind =]
theorem borelWeightChar_one_zero {E : Type*} [Field E] (τ : E →+* ℂ)
    (b : blockParabolicSubgroup ⟨1, id⟩ ℂ) :
    borelWeightChar (fun _ _ ↦ (0 : ℤ)) τ b = 1 := by
  change (∏ k : Fin 1, _) = 1
  rw [Fin.prod_univ_one]
  simp

end RegularWeight

/-! ### 3. CM Unitary Groups and Definite Unitary Automorphic Representations -/

section CMUnitary

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- Complex-conjugate height-one prime $\bar{w}$ of $\mathcal{O}_E$ induced by the canonical CM
involution `IsCMField.ringOfIntegersComplexConj E`. -/
@[expose]
def conjPrime (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) where
  asIdeal := w.asIdeal.comap (IsCMField.ringOfIntegersComplexConj E).toRingHom
  isPrime := w.isPrime.comap (IsCMField.ringOfIntegersComplexConj E).toRingHom
  ne_bot := by
    intro hbot
    obtain ⟨x, hxw, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hmem : (IsCMField.ringOfIntegersComplexConj E).symm x ∈
        w.asIdeal.comap (IsCMField.ringOfIntegersComplexConj E).toRingHom := by
      change IsCMField.ringOfIntegersComplexConj E
        ((IsCMField.ringOfIntegersComplexConj E).symm x) ∈ w.asIdeal
      simpa using hxw
    rw [hbot, Ideal.mem_bot] at hmem
    exact hx0 ((IsCMField.ringOfIntegersComplexConj E).symm.injective
      (hmem.trans (map_zero _).symm))

/-- Ideal membership characterization for the CM-conjugate prime `conjPrime E w`. -/
theorem mem_asIdeal_conjPrime_iff (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    x ∈ (conjPrime E w).asIdeal ↔ IsCMField.ringOfIntegersComplexConj E x ∈ w.asIdeal := by
  rfl

/-- `conjPrime E` is an involution on height-one primes of $\mathcal{O}_E$. -/
@[simp, grind =]
theorem conjPrime_conjPrime (w : HeightOneSpectrum (𝓞 E)) :
    conjPrime E (conjPrime E w) = w := by
  ext x
  change IsCMField.ringOfIntegersComplexConj E
    (IsCMField.ringOfIntegersComplexConj E x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
  have hinv : IsCMField.ringOfIntegersComplexConj E
      (IsCMField.ringOfIntegersComplexConj E x) = x := by
    ext
    exact IsCMField.complexConj_apply_apply E (x : E)
  rw [hinv]

/-- Canonical `StarRing` structure on $E \otimes_{E^+} A$ induced by complex conjugation on $E$ and
the identity on any commutative $E^+$-algebra $A$. -/
@[expose, instance_reducible]
def cmTensorStarRing (A : Type*) [CommRing A] [Algebra (maximalRealSubfield E) A] :
    StarRing (TensorProduct (maximalRealSubfield E) E A) where
  star := Algebra.TensorProduct.map
    (IsCMField.complexConj E).toAlgHom (AlgHom.id (maximalRealSubfield E) A)
  star_involutive z := by
    have hcomp := (Algebra.TensorProduct.map_comp
      (IsCMField.complexConj E).toAlgHom (IsCMField.complexConj E).toAlgHom
      (AlgHom.id (maximalRealSubfield E) A) (AlgHom.id (maximalRealSubfield E) A)).symm
    have hinv : (IsCMField.complexConj E).toAlgHom.comp (IsCMField.complexConj E).toAlgHom =
        AlgHom.id (maximalRealSubfield E) E := by
      ext x
      exact IsCMField.complexConj_apply_apply E x
    rw [hinv, AlgHom.id_comp, Algebra.TensorProduct.map_id] at hcomp
    exact DFunLike.congr_fun hcomp z
  star_mul x y := by
    rw [map_mul, mul_comm]
  star_add x y := map_add _ x y

/-- Unitary group $\mathrm{U}(J)(E \otimes_{E^+} A) \le \mathrm{GL}_n(E \otimes_{E^+} A)$ with
respect to `cmTensorStarRing E A`. -/
@[expose]
def cmUnitaryGroup {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (A : Type*) [CommRing A]
    [Algebra (maximalRealSubfield E) A] :
    Subgroup (GL (Fin n) (TensorProduct (maximalRealSubfield E) E A)) :=
  @UnitarySimilitude.U (Fin n) _ _ (TensorProduct (maximalRealSubfield E) E A) _
    (cmTensorStarRing E A)
    (J.map (Algebra.TensorProduct.includeLeft :
      E →ₐ[maximalRealSubfield E] TensorProduct (maximalRealSubfield E) E A).toRingHom)

/-- Pushforward homomorphism $\mathrm{U}(J_0)(R) \to \mathrm{U}(J)(E \otimes_{E^+} A)$ along any
ring homomorphism $\psi : R \to+* E \otimes_{E^+} A$ intertwining `star` with
`cmTensorStarRing E A` and mapping $J_0$ to $J \otimes 1$. -/
@[expose]
def cmUnitaryMap {n : ℕ} {R A : Type*} [CommRing R] [StarRing R] [CommRing A]
    [Algebra (maximalRealSubfield E) A]
    (J₀ : Matrix (Fin n) (Fin n) R) (J : Matrix (Fin n) (Fin n) E)
    (ψ : R →+* TensorProduct (maximalRealSubfield E) E A)
    (hψ_star : ∀ r : R, ψ (star r) = (cmTensorStarRing E A).star (ψ r))
    (hJ : J₀.map ψ = J.map (Algebra.TensorProduct.includeLeft :
      E →ₐ[maximalRealSubfield E] TensorProduct (maximalRealSubfield E) E A).toRingHom) :
    UnitarySimilitude.U J₀ →* cmUnitaryGroup E J A where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.map ψ g.1, by
      let _ : StarRing (TensorProduct (maximalRealSubfield E) E A) := cmTensorStarRing E A
      change Matrix.GeneralLinearGroup.map ψ g.1 ∈
        UnitarySimilitude.U (J.map (Algebra.TensorProduct.includeLeft :
          E →ₐ[maximalRealSubfield E] TensorProduct (maximalRealSubfield E) E A).toRingHom)
      rw [UnitarySimilitude.mem_U_iff, ← hJ]
      have hg : g.1.val * J₀ * (g.1.val)ᴴ = J₀ :=
        UnitarySimilitude.mem_U_iff.mp g.2
      have hH : ((Matrix.GeneralLinearGroup.map ψ g.1).val)ᴴ = (g.1.val)ᴴ.map ψ := by
        ext i j
        change star ((g.1.val).map ψ j i) = ((g.1.val)ᴴ.map ψ) i j
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
        exact (hψ_star (g.1.val j i)).symm
      rw [hH]
      change (g.1.val).map ψ * J₀.map ψ * (g.1.val)ᴴ.map ψ = J₀.map ψ
      rw [← Matrix.map_mul, ← Matrix.map_mul, hg]⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map ψ))
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map ψ) a.1 b.1)

/-- Base-change lift of an $R_0$-linear non-unital ring homomorphism $e : B_1 \to_{\mathrm{nu}} B_2$
to $E_0 \otimes_{R_0} B_1 \to_{\mathrm{nu}} E_0 \otimes_{R_0} B_2$. -/
@[expose]
def tensorNonUnitalLiftAux {R₀ E₀ B₁ B₂ : Type*}
    [CommRing R₀] [CommRing E₀] [Algebra R₀ E₀]
    [CommRing B₁] [Algebra R₀ B₁]
    [CommRing B₂] [Algebra R₀ B₂]
    (e : B₁ →ₙ+* B₂)
    (he_lin : ∀ (r : R₀) (b : B₁),
      e (algebraMap R₀ B₁ r * b) = algebraMap R₀ B₂ r * e b) :
    TensorProduct R₀ E₀ B₁ →ₙ+* TensorProduct R₀ E₀ B₂ := by
  let elin : B₁ →ₗ[R₀] B₂ :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun r b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact he_lin r b }
  let φ : TensorProduct R₀ E₀ B₁ →+ TensorProduct R₀ E₀ B₂ :=
    (TensorProduct.map (LinearMap.id : E₀ →ₗ[R₀] E₀) elin).toAddMonoidHom
  have hφ_tmul : ∀ (x : E₀) (b : B₁), φ (x ⊗ₜ[R₀] b) = x ⊗ₜ[R₀] e b :=
    fun x b ↦ TensorProduct.map_tmul (LinearMap.id : E₀ →ₗ[R₀] E₀) elin x b
  refine
    { toFun := φ
      map_mul' := fun z₁ z₂ ↦ ?_
      map_zero' := map_zero φ
      map_add' := map_add φ }
  exact TensorProduct.inductionOn z₁
    (fun x₁ b₁ ↦ TensorProduct.inductionOn z₂
      (fun x₂ b₂ ↦ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hφ_tmul, hφ_tmul, hφ_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, map_mul])
      (fun u v ihu ihv ↦ by
        rw [mul_add, map_add, ihu, ihv, map_add, mul_add]))
    (fun u v ihu ihv ↦ by
      rw [add_mul, map_add, ihu, ihv, map_add, add_mul])

/-- Action of `tensorNonUnitalLiftAux` on pure tensors $x \otimes b$. -/
@[simp]
lemma tensorNonUnitalLiftAux_tmul {R₀ E₀ B₁ B₂ : Type*}
    [CommRing R₀] [CommRing E₀] [Algebra R₀ E₀]
    [CommRing B₁] [Algebra R₀ B₁]
    [CommRing B₂] [Algebra R₀ B₂]
    (e : B₁ →ₙ+* B₂)
    (he_lin : ∀ (r : R₀) (b : B₁),
      e (algebraMap R₀ B₁ r * b) = algebraMap R₀ B₂ r * e b)
    (x : E₀) (b : B₁) :
    tensorNonUnitalLiftAux e he_lin (x ⊗ₜ[R₀] b) = x ⊗ₜ[R₀] e b :=
  rfl

/-- Lift of a non-unital $R_0$-linear homomorphism $e : B_1 \to_{\mathrm{nu}} B_2$ to unitary
groups attached to an abstract conjugation $\sigma_E$ on $E_0$. -/
@[expose]
def unitaryLiftOfAbstractConj {R₀ E₀ : Type*}
    [CommRing R₀] [CommRing E₀] [Algebra R₀ E₀]
    (σE : E₀ →ₐ[R₀] E₀)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E₀)
    {B₁ B₂ : Type*}
    [CommRing B₁] [Algebra R₀ B₁]
    [CommRing B₂] [Algebra R₀ B₂]
    (st₁ : StarRing (TensorProduct R₀ E₀ B₁))
    (st₂ : StarRing (TensorProduct R₀ E₀ B₂))
    (hst₁ : ∀ (x : E₀) (b : B₁), st₁.star (x ⊗ₜ[R₀] b) = σE x ⊗ₜ[R₀] b)
    (hst₂ : ∀ (x : E₀) (b : B₂), st₂.star (x ⊗ₜ[R₀] b) = σE x ⊗ₜ[R₀] b)
    (e : B₁ →ₙ+* B₂)
    (he_lin : ∀ (r : R₀) (b : B₁),
      e (algebraMap R₀ B₁ r * b) = algebraMap R₀ B₂ r * e b) :
    @UnitarySimilitude.U (Fin n) _ _ (TensorProduct R₀ E₀ B₁) _ st₁
      (J.map (Algebra.TensorProduct.includeLeft :
        E₀ →ₐ[R₀] TensorProduct R₀ E₀ B₁).toRingHom) →*
    @UnitarySimilitude.U (Fin n) _ _ (TensorProduct R₀ E₀ B₂) _ st₂
      (J.map (Algebra.TensorProduct.includeLeft :
        E₀ →ₐ[R₀] TensorProduct R₀ E₀ B₂).toRingHom) := by
  let _ : StarRing (TensorProduct R₀ E₀ B₁) := st₁
  let _ : StarRing (TensorProduct R₀ E₀ B₂) := st₂
  let eT := tensorNonUnitalLiftAux (E₀ := E₀) e he_lin
  let inc₁ : E₀ →+* TensorProduct R₀ E₀ B₁ :=
    (Algebra.TensorProduct.includeLeft : E₀ →ₐ[R₀] TensorProduct R₀ E₀ B₁).toRingHom
  let inc₂ : E₀ →+* TensorProduct R₀ E₀ B₂ :=
    (Algebra.TensorProduct.includeLeft : E₀ →ₐ[R₀] TensorProduct R₀ E₀ B₂).toRingHom
  have hstar : ∀ z : TensorProduct R₀ E₀ B₁, eT (star z) = star (eT z) := by
    intro z
    refine TensorProduct.inductionOn z (fun x b ↦ ?_) (fun u v ihu ihv ↦ ?_)
    · change eT (st₁.star (x ⊗ₜ[R₀] b)) = st₂.star (eT (x ⊗ₜ[R₀] b))
      rw [hst₁, tensorNonUnitalLiftAux_tmul, tensorNonUnitalLiftAux_tmul, hst₂]
    · rw [star_add, map_add, ihu, ihv, map_add, star_add]
  have hleft : ∀ (x : E₀) (z : TensorProduct R₀ E₀ B₁),
      eT (inc₁ x * z) = inc₂ x * eT z := by
    intro x z
    refine TensorProduct.inductionOn z (fun y b ↦ ?_) (fun u v ihu ihv ↦ ?_)
    · dsimp only [inc₁, inc₂, eT]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, tensorNonUnitalLiftAux_tmul,
        tensorNonUnitalLiftAux_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
    · rw [mul_add, map_add, ihu, ihv, map_add, mul_add]
  have hright : ∀ (z : TensorProduct R₀ E₀ B₁) (x : E₀),
      eT (z * inc₁ x) = eT z * inc₂ x := by
    intro z x
    rw [mul_comm z, hleft, mul_comm]
  refine
    { toFun := fun g ↦ ⟨glOfNonUnitalRingHomU n eT g.1, ?_⟩
      map_one' := Subtype.ext (map_one (glOfNonUnitalRingHomU n eT))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (glOfNonUnitalRingHomU n eT) a.1 b.1) }
  rw [UnitarySimilitude.mem_U_iff]
  have hg : g.1.val * J.map inc₁ * (g.1.val)ᴴ = J.map inc₁ :=
    UnitarySimilitude.mem_U_iff.mp g.2
  set δ := g.1.val - 1
  have hg1 : g.1.val = 1 + δ := by
    simp [δ]
  have hrel₁ : δ * J.map inc₁ + J.map inc₁ * δᴴ + δ * J.map inc₁ * δᴴ = 0 := by
    have hexp : (1 + δ) * J.map inc₁ * (1 + δᴴ) - J.map inc₁ =
        δ * J.map inc₁ + J.map inc₁ * δᴴ + δ * J.map inc₁ * δᴴ := by
      noncomm_ring
    have hconj : (1 + δ)ᴴ = 1 + δᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    rw [← hexp, ← hconj, ← hg1, hg, sub_self]
  have hmap_ct : (δ.map eT)ᴴ = (δᴴ).map eT := by
    ext i j
    simp [Matrix.conjTranspose_apply, hstar]
  have hmap_mulR : (δ * J.map inc₁).map eT = δ.map eT * J.map inc₂ := by
    ext i j
    simp [Matrix.mul_apply, map_sum, hright]
  have hmap_mulL : (J.map inc₁ * δᴴ).map eT = J.map inc₂ * (δ.map eT)ᴴ := by
    rw [hmap_ct]
    ext i j
    simp [Matrix.mul_apply, map_sum, hleft]
  have hmap_mul3 : (δ * J.map inc₁ * δᴴ).map eT = δ.map eT * J.map inc₂ * (δ.map eT)ᴴ := by
    rw [hmap_ct, ← hmap_mulR]
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hrel₂ : δ.map eT * J.map inc₂ + J.map inc₂ * (δ.map eT)ᴴ +
      δ.map eT * J.map inc₂ * (δ.map eT)ᴴ = 0 := by
    rw [← hmap_mul3, ← hmap_mulR, ← hmap_mulL]
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      ← map_add, ← map_add, ← Matrix.add_apply, ← Matrix.add_apply, hrel₁, Matrix.zero_apply,
      Matrix.zero_apply, map_zero]
  change (1 + δ.map eT) * J.map inc₂ * (1 + δ.map eT)ᴴ = J.map inc₂
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
  have hexp₂ : (1 + δ.map eT) * J.map inc₂ * (1 + (δ.map eT)ᴴ) =
      J.map inc₂ + (δ.map eT * J.map inc₂ + J.map inc₂ * (δ.map eT)ᴴ +
        δ.map eT * J.map inc₂ * (δ.map eT)ᴴ) := by
    noncomm_ring
  rw [hexp₂, hrel₂, add_zero]

/-- Specialization of `unitaryLiftOfAbstractConj` to CM unitary groups `cmUnitaryGroup E J`. -/
@[expose]
def unitaryLiftOfCMLinear {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {B₁ B₂ : Type*}
    [CommRing B₁] [Algebra (maximalRealSubfield E) B₁]
    [CommRing B₂] [Algebra (maximalRealSubfield E) B₂]
    (e : B₁ →ₙ+* B₂)
    (he_lin : ∀ (r : maximalRealSubfield E) (b : B₁),
      e (algebraMap (maximalRealSubfield E) B₁ r * b) =
        algebraMap (maximalRealSubfield E) B₂ r * e b) :
    cmUnitaryGroup E J B₁ →* cmUnitaryGroup E J B₂ :=
  unitaryLiftOfAbstractConj (IsCMField.complexConj E).toAlgHom J
    (cmTensorStarRing E B₁) (cmTensorStarRing E B₂)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) e he_lin

/-- Canonical single-place unitary group embedding $\mathrm{U}(J)(E \otimes_{E^+} E^+_v) \to
\mathrm{U}(J)(E \otimes_{E^+} \mathbb{A}_{E^+})$ at a finite place $v$ of $E^+$. -/
@[expose]
def uOfAdicCompletion {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    cmUnitaryGroup E J (v.adicCompletion (maximalRealSubfield E)) →*
      cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  unitaryLiftOfCMLinear E J
    (finitePlaceNonUnitalHomU (maximalRealSubfield E) v)
    (fun r b ↦ by
      refine Prod.ext ?_ (FiniteAdeleRing.ext (maximalRealSubfield E) fun w ↦ ?_)
      · change (AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
            (algebraMap (maximalRealSubfield E) (v.adicCompletion (maximalRealSubfield E)) r * b +
              1) - 1).1 =
          (algebraMap (maximalRealSubfield E)
            (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r).1 *
            (AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
              (b + 1) - 1).1
        rw [fst_ofAdic_sub_oneU, fst_ofAdic_sub_oneU, mul_zero]
      · change (AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
            (algebraMap (maximalRealSubfield E) (v.adicCompletion (maximalRealSubfield E)) r * b +
              1) - 1).2 w =
          (algebraMap (maximalRealSubfield E)
            (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r).2 w *
            (AdeleRing.ofAdicCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
              (b + 1) - 1).2 w
        by_cases hw : w = v
        · subst hw
          rw [snd_ofAdic_sub_one_selfU, snd_ofAdic_sub_one_selfU, AdeleRing.algebraMap_snd_apply]
          rfl
        · rw [snd_ofAdic_sub_one_of_neU _ hw, snd_ofAdic_sub_one_of_neU _ hw, mul_zero])

/-- Canonical single-place unitary group embedding $\mathrm{U}(J)(E \otimes_{E^+} E^+_v) \to
\mathrm{U}(J)(E \otimes_{E^+} \mathbb{A}_{E^+})$ at an archimedean place $v$ of $E^+$. -/
@[expose]
def uOfCompletion {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (v : InfinitePlace (maximalRealSubfield E)) :
    cmUnitaryGroup E J v.Completion →*
      cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  unitaryLiftOfCMLinear E J
    (infinitePlaceNonUnitalHomU (maximalRealSubfield E) v)
    (fun r b ↦ by
      refine Prod.ext (funext fun w ↦ ?_) ?_
      · change (AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
            (algebraMap (maximalRealSubfield E) v.Completion r * b + 1) - 1).1 w =
          (algebraMap (maximalRealSubfield E)
            (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r).1 w *
            (AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
              (b + 1) - 1).1 w
        by_cases hw : w = v
        · subst hw
          rw [fst_ofComp_sub_one_selfU, fst_ofComp_sub_one_selfU]
          rfl
        · rw [fst_ofComp_sub_one_of_neU _ hw, fst_ofComp_sub_one_of_neU _ hw, mul_zero]
      · change (AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
            (algebraMap (maximalRealSubfield E) v.Completion r * b + 1) - 1).2 =
          (algebraMap (maximalRealSubfield E)
            (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) r).2 *
            (AdeleRing.ofCompletion (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) v
              (b + 1) - 1).2
        rw [snd_ofComp_sub_oneU, snd_ofComp_sub_oneU, mul_zero])

variable {E}

/-- Predicate asserting that $J \in M_n(E)$ ($n \ge 1$) is a nondegenerate totally positive-definite
Hermitian form over the CM field $E$, so that $\mathrm{U}(J)(E^+_v) \cong \mathrm{U}(n)$ is compact
at every archimedean place $v$ of $E^+$. -/
@[expose]
def IsTotallyDefiniteHermitianMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Prop :=
  1 ≤ n ∧
  Jᴴ = J ∧
  IsUnit J.det ∧
  ∀ τ : E →+* ℂ, Matrix.PosDef (J.map τ)

/-- Equivalence unfolding `IsTotallyDefiniteHermitianMatrix`. -/
theorem isTotallyDefiniteHermitianMatrix_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    IsTotallyDefiniteHermitianMatrix J ↔
      1 ≤ n ∧ Jᴴ = J ∧ IsUnit J.det ∧ ∀ τ : E →+* ℂ, Matrix.PosDef (J.map τ) := by
  rfl

/-- Predicate asserting that an adelic $\mathrm{GL}_n(\mathbb{A}_E)$-representation $\pi$ is regular
$C$-algebraic of weight $a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,n \to \mathbb{Z}$: $a$ satisfies
`IsRegularCAlgebraicWeight a`, and at every archimedean place $w$ of $E$ (with $E_w \simeq
\mathbb{C}$ via `ringEquivComplexOfIsComplex`), a dense $\mathrm{GL}_n(E_w)$-invariant subspace
embeds equivariantly into the continuous unitary Borel principal series of character
`borelWeightChar a w.embedding`. -/
@[expose]
def IsRegularAlgebraicCuspidalOfWeight {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a : (E →+* ℂ) → Fin n → ℤ)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H) : Prop :=
  IsRegularCAlgebraicWeight a ∧
  ∀ w : InfinitePlace E,
    let ew : w.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    ∃ (Ww : Submodule ℂ H) (jw : Ww →ₗ[ℂ] (GL (Fin n) ℂ → ℂ)),
      Dense (Ww : Set H) ∧
      (∀ (g : GL (Fin n) ℂ) (x : Ww),
        π (glOfCompletion E n w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) x.1 ∈ Ww) ∧
      Function.Injective jw ∧
      (∀ (x : Ww) (h g : GL (Fin n) ℂ)
          (hx' : π (glOfCompletion E n w
            (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 ∈ Ww),
        jw ⟨π (glOfCompletion E n w
          (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1, hx'⟩ g =
          jw x (g * h)) ∧
      ∀ x : Ww,
        Continuous (jw x) ∧
        ∀ (b : blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ),
          jw x (b.1 * g) = (borelWeightChar a w.embedding b : ℂ) * jw x g

/-- Equivalence unfolding `IsRegularAlgebraicCuspidalOfWeight`. -/
theorem isRegularAlgebraicCuspidalOfWeight_iff {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a : (E →+* ℂ) → Fin n → ℤ)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H) :
    IsRegularAlgebraicCuspidalOfWeight a π ↔
      IsRegularCAlgebraicWeight a ∧
      ∀ w : InfinitePlace E,
        let ew : w.Completion ≃+* ℂ :=
          InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
        ∃ (Ww : Submodule ℂ H) (jw : Ww →ₗ[ℂ] (GL (Fin n) ℂ → ℂ)),
          Dense (Ww : Set H) ∧
          (∀ (g : GL (Fin n) ℂ) (x : Ww),
            π (glOfCompletion E n w (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) x.1 ∈
              Ww) ∧
          Function.Injective jw ∧
          (∀ (x : Ww) (h g : GL (Fin n) ℂ)
              (hx' : π (glOfCompletion E n w
                (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 ∈ Ww),
            jw ⟨π (glOfCompletion E n w
              (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1, hx'⟩ g =
              jw x (g * h)) ∧
          ∀ x : Ww,
            Continuous (jw x) ∧
            ∀ (b : blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ),
              jw x (b.1 * g) = (borelWeightChar a w.embedding b : ℂ) * jw x g := by
  rfl

/-- Diagonal rational-to-adelic embedding $\mathrm{U}(J)(E) \to
\mathrm{U}(J)(E \otimes_{E^+} \mathbb{A}_{E^+})$. -/
@[expose]
def cmRatToAdelicU {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    UnitarySimilitude.U J →*
      cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
  cmUnitaryMap E J J
    (Algebra.TensorProduct.includeLeft :
      E →ₐ[maximalRealSubfield E]
        TensorProduct (maximalRealSubfield E) E
          (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))).toRingHom
    (fun _ ↦ rfl)
    rfl

/-- Promote an invertible square matrix over a field $K$ to an element of $\mathrm{GL}_n(K)$. -/
@[expose]
def glOfDetIsUnit {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det) : GL (Fin n) K :=
  let _ : Invertible M.det := invertibleOfNonzero hM.ne_zero
  Matrix.unitOfDetInvertible M

/-- Canonical global definite unitary automorphic representation predicate for a unitary
topologically irreducible Hilbert-space representation $\pi$ of $\mathrm{U}(J)(\mathbb{A}_{E^+})$:
1. $J$ is totally positive-definite Hermitian (`IsTotallyDefiniteHermitianMatrix J`) and $a$ is a
   regular $C$-algebraic weight (`IsRegularCAlgebraicWeight a`);
2. $\pi$ embeds densely and equivariantly into continuous left-$\mathrm{U}(J)(E)$-invariant
   functions on $\mathrm{U}(J)(\mathbb{A}_{E^+})$;
3. at every complex embedding $\tau : E \to+* \mathbb{C}$, the archimedean component of $\pi$ at
   $\tau|_{E^+}$ pulled back along any $E$-compatible $*$-homomorphism
   $\psi_\infty : \mathbb{C} \to+* E \otimes_{E^+} E^+_{v_\infty}$
   ($\psi_\infty(\tau(x)) = x \otimes 1$) contains the compact unitary restriction of a holomorphic
   $\mathrm{GL}_n(\mathbb{C})$ representation of upper-triangular Borel highest weight
   $k \mapsto -a_\tau(n - 1 - k)$;
4. at every finite place $v \notin S_0$ of $E^+$ splitting in $E$ as $w \bar{w}$, pulling $\pi$
   back along any $E$-compatible split $*$-homomorphism
   $\psi_{\mathrm{split}} : \mathrm{SwapProd}(E_w) \to+* E \otimes_{E^+} E^+_v$
   ($\psi_{\mathrm{split}}(\iota_w(x), \iota_w(c(x))) = x \otimes 1$) gives a $K_w$-spherical
   representation acting via `sphericalCosetTerm` with Satake parameter
   `α_split v w hw hsplit hv`. -/
@[expose]
def IsDefiniteUnitaryAutomorphicRep {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E)
    (a : (E →+* ℂ) → Fin n → ℤ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ
      (cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) H)
    (α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin n → ℂˣ) : Prop :=
  let A_pos := AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
  let _ : TopologicalSpace (TensorProduct (maximalRealSubfield E) E A_pos) :=
    @moduleTopology A_pos _ (TensorProduct (maximalRealSubfield E) E A_pos) _
      (Algebra.TensorProduct.includeRight :
        A_pos →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E A_pos).toRingHom.toModule.toSMul
  IsTotallyDefiniteHermitianMatrix J ∧
  IsRegularCAlgebraicWeight a ∧
  (∀ g, π g ∈ unitary (H →L[ℂ] H)) ∧
  (∀ x : H, Continuous (fun g ↦ π g x)) ∧
  TopologicalGroup.IsTopologicallyIrreducible π ∧
  (∃ (W : Submodule ℂ H)
      (ι : W →ₗ[ℂ] (cmUnitaryGroup E J A_pos → ℂ)),
    Dense (W : Set H) ∧
    (∀ g (w : W), π g w.1 ∈ W) ∧
    Function.Injective ι ∧
    (∀ (w : W) h g (hw' : π h w.1 ∈ W), ι ⟨π h w.1, hw'⟩ g = ι w (g * h)) ∧
    ∀ w : W, Continuous (ι w) ∧
      ∀ (γ : UnitarySimilitude.U J) g,
        ι w (cmRatToAdelicU J γ * g) = ι w g) ∧
  (∀ (τ : E →+* ℂ) (v_inf : InfinitePlace (maximalRealSubfield E))
      (ψ_inf : ℂ →+* TensorProduct (maximalRealSubfield E) E v_inf.Completion)
      (hψ_inf : ∀ z : ℂ,
        ψ_inf (star z) = (cmTensorStarRing E v_inf.Completion).star (ψ_inf z))
      (hψ_compat : ∀ x : E,
        ψ_inf (τ x) = x ⊗ₜ[maximalRealSubfield E] (1 : v_inf.Completion))
      (hJ_eq : (J.map τ).map ψ_inf = J.map (Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E v_inf.Completion).toRingHom)
      (C_τ : GL (Fin n) ℂ)
      (hC_τ : C_τ.val * J.map τ * (C_τ.val)ᴴ = 1),
      ∃ (d : ℕ) (ρ_alg : GL (Fin n) ℂ →* GL (Fin d) ℂ)
        (j_alg : (Fin d → ℂ) →ₗ[ℂ] H) (v_hw : Fin d → ℂ),
        (∀ p q : Fin d, DifferentiableOn ℂ
          (fun M : Matrix (Fin n) (Fin n) ℂ ↦
            @dite _ (IsUnit M.det) (Classical.propDecidable _)
              (fun hM ↦ (ρ_alg (glOfDetIsUnit M hM)).val p q) (fun _ ↦ 0))
          {M : Matrix (Fin n) (Fin n) ℂ | IsUnit M.det}) ∧
        Function.Injective j_alg ∧
        v_hw ≠ 0 ∧
        (∀ b : blockParabolicSubgroup ⟨n, id⟩ ℂ,
          (ρ_alg b.1).val.mulVec v_hw =
            ((∏ k : Fin n, (borelDiagUnit k b) ^ (-a τ (Fin.rev k)) : ℂˣ) : ℂ) • v_hw) ∧
        ∀ (u : UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) ℂ)) (x : Fin d → ℂ),
          let uJ : UnitarySimilitude.U (J.map τ) :=
            ⟨C_τ⁻¹ * u.1 * C_τ, UnitarySimilitude.mem_U_iff.mpr (by
              have hu : u.1.val * (u.1.val)ᴴ = 1 := by
                simpa using UnitarySimilitude.mem_U_iff.mp u.2
              have hCinv : (C_τ⁻¹).val * C_τ.val = 1 := Units.inv_mul C_τ
              calc ((C_τ⁻¹ * u.1 * C_τ).val) * J.map τ * ((C_τ⁻¹ * u.1 * C_τ).val)ᴴ
                  = (C_τ⁻¹).val * u.1.val * (C_τ.val * J.map τ * (C_τ.val)ᴴ) *
                      (u.1.val)ᴴ * ((C_τ⁻¹).val)ᴴ := by
                        simp only [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
                _ = (C_τ⁻¹).val * (u.1.val * (u.1.val)ᴴ) * ((C_τ⁻¹).val)ᴴ := by
                      rw [hC_τ, Matrix.mul_one]
                      simp only [Matrix.mul_assoc]
                _ = (C_τ⁻¹).val * ((C_τ⁻¹).val)ᴴ := by rw [hu, Matrix.mul_one]
                _ = (C_τ⁻¹).val * (C_τ.val * J.map τ * (C_τ.val)ᴴ) * ((C_τ⁻¹).val)ᴴ := by
                      rw [hC_τ, Matrix.mul_one]
                _ = J.map τ := by
                      have h1 : (C_τ.val)ᴴ * ((C_τ⁻¹).val)ᴴ = 1 := by
                        rw [← Matrix.conjTranspose_mul, hCinv, Matrix.conjTranspose_one]
                      calc (C_τ⁻¹).val * (C_τ.val * J.map τ * (C_τ.val)ᴴ) * ((C_τ⁻¹).val)ᴴ
                          = ((C_τ⁻¹).val * C_τ.val) * J.map τ *
                              ((C_τ.val)ᴴ * ((C_τ⁻¹).val)ᴴ) := by
                                simp only [Matrix.mul_assoc]
                        _ = J.map τ := by rw [hCinv, h1, Matrix.one_mul, Matrix.mul_one])⟩
          j_alg ((ρ_alg u.1).val.mulVec x) =
            π (uOfCompletion E J v_inf (cmUnitaryMap E (J.map τ) J ψ_inf hψ_inf hJ_eq uJ))
              (j_alg x)) ∧
  ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (w : HeightOneSpectrum (𝓞 E))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hsplit : w ≠ conjPrime E w)
    (hv : v ∉ S₀)
    (J_w : GL (Fin n) (w.adicCompletion E))
    (ψ_split : UnitarySimilitude.SwapProd (w.adicCompletion E) →+*
      TensorProduct (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E)))
    (hψ_split : ∀ z : UnitarySimilitude.SwapProd (w.adicCompletion E),
      ψ_split (star z) =
        (cmTensorStarRing E (v.adicCompletion (maximalRealSubfield E))).star (ψ_split z))
    (hψ_split_compat : ∀ x : E,
      ψ_split (UnitarySimilitude.SwapProd.mk
        (algebraMap E (w.adicCompletion E) x,
         algebraMap E (w.adicCompletion E) (IsCMField.complexConj E x))) =
        x ⊗ₜ[maximalRealSubfield E] (1 : v.adicCompletion (maximalRealSubfield E)))
    (hJ_split : (UnitarySimilitude.SwapProd.pairMatrix J_w.val J_w.valᵀ).map ψ_split =
      J.map (Algebra.TensorProduct.includeLeft :
        E →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E
            (v.adicCompletion (maximalRealSubfield E))).toRingHom),
    let locHom : GL (Fin n) (w.adicCompletion E) →*
        cmUnitaryGroup E J (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
      (uOfAdicCompletion E J v).comp
        ((cmUnitaryMap E (UnitarySimilitude.SwapProd.pairMatrix J_w.val J_w.valᵀ) J
          ψ_split hψ_split hJ_split).comp
          (uHermSwapProdMulEquiv J_w).symm.toMonoidHom)
    ∃ (x₀ : H) (hinv : ∀ k ∈ localHyperspecialSubgroup E n w, π (locHom k) x₀ = x₀),
      x₀ ≠ 0 ∧
      ∀ (ϖ : (w.adicCompletion E)ˣ), TauCeti.IsUniformizer (w.adicCompletion E) ϖ →
        ∀ k : Fin n,
          ∃ hfin : Finite (localHyperspecialSubgroup E n w ⧸
              sphericalDoubleCosetStab E n w ϖ (k.1 + 1)),
            (@Finset.univ (localHyperspecialSubgroup E n w ⧸
                sphericalDoubleCosetStab E n w ϖ (k.1 + 1))
              (@Fintype.ofFinite _ hfin)).sum
              (sphericalCosetTerm π locHom x₀ hinv ϖ (k.1 + 1)) =
              (((Ideal.absNorm w.asIdeal : ℂ) ^
                ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                MvPolynomial.aeval (fun j : Fin n ↦ (α_split v w hw hsplit hv j : ℂ))
                  (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀

end CMUnitary

/-! ### 4. Standard-Axiom Base Case and Hypothesis-Sharpness Counterexamples -/

section DefiniteUnitaryWitnesses

private lemma submodule_complex_eq_bot_or_eq_topU (W : Submodule ℂ ℂ) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : ∃ z ∈ W, z ≠ 0
  · rcases h with ⟨z, hz, hz0⟩
    refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    have hsmul : (x * z⁻¹) • z ∈ W := W.smul_mem (x * z⁻¹) hz
    rwa [smul_eq_mul, inv_mul_cancel_right₀ hz0] at hsmul
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
    by_contra hx0
    exact h ⟨x, hx, hx0⟩

/-- **Unmarked Rank-One Definite Unitary Automorphic Base Case (under standard Lean axioms)**: over
every CM number field $E$, the trivial unitary representation on $\mathbb{C}$ of
$\mathrm{U}(I_1)(\mathbb{A}_{E^+})$ satisfies `IsDefiniteUnitaryAutomorphicRep` for weight $a = 0$
and split-place Satake parameter $\alpha_{\mathrm{split}} = 1$. -/
theorem isDefiniteUnitaryAutomorphicRep_one (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    IsDefiniteUnitaryAutomorphicRep
      (1 : Matrix (Fin 1) (Fin 1) E)
      (fun _ _ ↦ (0 : ℤ))
      ∅
      (ContRepresentation.ofMonoidHom 1 :
        ContRepresentation ℂ
          (cmUnitaryGroup E (1 : Matrix (Fin 1) (Fin 1) E)
            (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))
          ℂ)
      (fun _ _ _ _ _ _ ↦ (1 : ℂˣ)) := by
  let A_pos := AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
  let _ : TopologicalSpace (TensorProduct (maximalRealSubfield E) E A_pos) :=
    @moduleTopology A_pos _ (TensorProduct (maximalRealSubfield E) E A_pos) _
      (Algebra.TensorProduct.includeRight :
        A_pos →ₐ[maximalRealSubfield E]
          TensorProduct (maximalRealSubfield E) E A_pos).toRingHom.toModule.toSMul
  refine ⟨?_, ⟨fun _ ↦ antitone_const, fun _ _ ↦ by simp⟩, ?_, fun _ ↦ continuous_const,
    ⟨inferInstance, fun W _ _ ↦ submodule_complex_eq_bot_or_eq_topU W⟩, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, Matrix.conjTranspose_one, by simp, fun τ ↦ ?_⟩
    have hmap1 : (1 : Matrix (Fin 1) (Fin 1) E).map τ =
        Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hmap1]
    exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
  · rw [← ContRepresentation.isUnitary_iff_mem_unitary, ContRepresentation.isUnitary_iff_norm_map]
    intro _ _
    rfl
  · let ι : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ]
        (cmUnitaryGroup E (1 : Matrix (Fin 1) (Fin 1) E) A_pos → ℂ) :=
      { toFun := fun c _ ↦ (c : ℂ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨⊤, ι, dense_univ, fun _ _ ↦ trivial, fun x y h ↦ Subtype.ext (congrFun h 1),
      fun _ _ _ _ ↦ rfl, fun _ ↦ ⟨continuous_const, fun _ _ ↦ rfl⟩⟩
  · intro τ v_inf ψ_inf hψ_inf _ hJ_eq C_τ hC_τ
    refine ⟨1, 1, { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q
      fin_cases p
      fin_cases q
      refine (differentiableOn_const (1 : ℂ)).congr fun M (hM : IsUnit M.det) ↦ ?_
      have hM0 : M 0 0 ≠ 0 := by
        simpa [Matrix.det_fin_one] using hM
      simp [hM0]
    · intro v₁ v₂ h
      ext i
      fin_cases i
      exact h
    · intro h0
      exact one_ne_zero (congrFun h0 0)
    · intro b
      ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
    · intro u x
      simp
      rfl
  · intro v w hw hsplit hv J_w ψ_split hψ_split _ hJ_split
    let locHom : GL (Fin 1) (w.adicCompletion E) →*
        cmUnitaryGroup E (1 : Matrix (Fin 1) (Fin 1) E) A_pos :=
      (uOfAdicCompletion E (1 : Matrix (Fin 1) (Fin 1) E) v).comp
        ((cmUnitaryMap E (UnitarySimilitude.SwapProd.pairMatrix J_w.val J_w.valᵀ)
          (1 : Matrix (Fin 1) (Fin 1) E) ψ_split hψ_split hJ_split).comp
          (uHermSwapProdMulEquiv J_w).symm.toMonoidHom)
    have hinv1 : ∀ k ∈ localHyperspecialSubgroup E 1 w,
        (ContRepresentation.ofMonoidHom 1 :
          ContRepresentation ℂ (cmUnitaryGroup E (1 : Matrix (Fin 1) (Fin 1) E) A_pos) ℂ)
          (locHom k) (1 : ℂ) = 1 :=
      fun _ _ ↦ by rfl
    refine ⟨1, hinv1, one_ne_zero, fun ϖ _ k ↦ ?_⟩
    fin_cases k
    have hsub : Subsingleton (localHyperspecialSubgroup E 1 w ⧸
        sphericalDoubleCosetStab E 1 w ϖ 1) := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      rw [mem_sphericalDoubleCosetStab_iff]
      have hcomm : (fundamentalCoweightDiag (n := 1) ϖ 1)⁻¹ * (u₁⁻¹ * u₂).1 *
          fundamentalCoweightDiag (n := 1) ϖ 1 = (u₁⁻¹ * u₂).1 := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        have hmul_inv : ((fundamentalCoweightDiag (n := 1) ϖ 1)⁻¹).val 0 0 *
            (fundamentalCoweightDiag (n := 1) ϖ 1).val 0 0 = 1 := by
          have h1 := congrFun (congrFun (Units.inv_mul (fundamentalCoweightDiag (n := 1) ϖ 1)) 0) 0
          rwa [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Matrix.one_apply_eq] at h1
        linear_combination (u₁⁻¹ * u₂).1.val 0 0 * hmul_inv
      rw [hcomm]
      exact (u₁⁻¹ * u₂).2
    let q₀ : localHyperspecialSubgroup E 1 w ⧸ sphericalDoubleCosetStab E 1 w ϖ 1 :=
      Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab E 1 w ϖ 1)) 1
    refine ⟨Finite.of_subsingleton, ?_⟩
    have huniv : @Finset.univ (localHyperspecialSubgroup E 1 w ⧸
        sphericalDoubleCosetStab E 1 w ϖ 1)
        (@Fintype.ofFinite _ Finite.of_subsingleton) = {q₀} := by
      ext q
      simp [Subsingleton.elim q q₀]
    rw [huniv, Finset.sum_singleton]
    dsimp only [q₀]
    rw [sphericalCosetTerm_mk]
    have hexp0 : ((((0 + 1 : ℕ) : ℝ) * ((1 - (0 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) = 0 := by
      norm_num
    have hesymm1 : MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : ℂ))
        (MvPolynomial.esymm (Fin 1) ℂ 1) = 1 := by
      have hc := coeff_unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ (1 : ℂ)) 1
      rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_one] at hc
      have hcoeff1 : (1 - C (1 : ℂ) * X).coeff 1 = -1 := by
        simp [Polynomial.coeff_one]
      rw [hcoeff1, pow_one] at hc
      linear_combination hc
    rw [hexp0, Complex.cpow_zero, one_mul, Units.val_one, hesymm1, one_smul]
    rfl

/-- **Sharpness of Positive-Definiteness in `IsTotallyDefiniteHermitianMatrix` (under standard Lean
axioms)**: over every CM number field $E$, the rank-$2$ nondegenerate Hermitian form
$\mathrm{diag}(1, -1) \in M_2(E)$ satisfies $J^{\mathsf{H}} = J$ and $\det J = -1 \in E^\times$,
yet fails `IsTotallyDefiniteHermitianMatrix`. -/
theorem exists_hermitian_det_unit_not_totallyDefinite
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    ∃ J : Matrix (Fin 2) (Fin 2) E,
      Jᴴ = J ∧ IsUnit J.det ∧ ¬ IsTotallyDefiniteHermitianMatrix J := by
  let J : Matrix (Fin 2) (Fin 2) E :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : E) else (-1 : E))
  refine ⟨J, ?_, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp [J]
      · simp [J]
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [J, Matrix.conjTranspose_apply, hij, hji]
  · have hdet : J.det = -1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      simp
    rw [hdet]
    exact isUnit_one.neg
  · intro hdef
    let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
    have hpd := hdef.2.2.2 w₀.embedding
    have hmapJ : J.map w₀.embedding =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else (-1 : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · simp [J]
        · simp [J]
      · simp [J, hij]
    rw [hmapJ, Matrix.posDef_diagonal_iff] at hpd
    have hneg := hpd 1
    norm_num at hneg

/-- **Sharpness of Conjugate-Self-Dual Weight Symmetry in `IsRegularCAlgebraicWeight` (under
standard Lean axioms)**: over every number field $E$, the constant nonzero weight $a_\tau(0) = 1$
is `Antitone` at every complex embedding $\tau : E \to+* \mathbb{C}$, yet fails
`IsRegularCAlgebraicWeight`. -/
theorem exists_antitone_weight_not_regularCAlgebraic
    (E : Type*) [Field E] [NumberField E] :
    ∃ a : (E →+* ℂ) → Fin 1 → ℤ,
      (∀ τ : E →+* ℂ, Antitone (a τ)) ∧ ¬ IsRegularCAlgebraicWeight a := by
  refine ⟨fun _ _ ↦ 1, fun _ ↦ antitone_const, ?_⟩
  intro hreg
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  have hsym := hreg.2 w₀.embedding 0
  norm_num at hsym

end DefiniteUnitaryWitnesses

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
