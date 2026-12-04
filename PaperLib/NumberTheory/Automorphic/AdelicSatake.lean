/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AutomorphicForm.RankinSelbergSchur
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adelic Satake Parameters, Spherical Hecke Eigenvalues, and Characteristic-Polynomial Peeling

Under standard Lean axioms, this module formalizes local adelic $\mathrm{GL}_n$ embeddings,
choice-free spherical Hecke coset operators, unramified Satake polynomial uniqueness,
Koszul–Lefschetz alternating-trace identities, disjoint characteristic-polynomial peeling, and
hypothesis-sharpness counterexamples:

1. **Local adelic $\mathrm{GL}_n$ embeddings, spherical Hecke operators, and Satake uniqueness**:
   `AutomorphicForm.glOfAdicCompletion`, `AutomorphicForm.glOfCompletion`,
   `AutomorphicForm.localHyperspecialSubgroup`, `AutomorphicForm.diagonalGL`,
   `AutomorphicForm.fundamentalCoweightDiag`, `AutomorphicForm.sphericalDoubleCosetStab`,
   `AutomorphicForm.sphericalCosetTerm`, `AutomorphicForm.unramifiedSatakeInvPoly`,
   `AutomorphicForm.HasUnramifiedSatakeParameter`,
   `AutomorphicForm.unramifiedSatakeInvPoly_eq_of_hasUnramifiedSatakeParameter`, and
   `AutomorphicForm.partialStandardLIdealCoeff`.
2. **Koszul–Lefschetz alternating traces and disjoint characteristic-polynomial peeling**:
   `AutomorphicForm.odd_rank_hilbert_reciprocity_div_four`,
   `AutomorphicForm.vieta_koszul_alternating_trace`,
   `AutomorphicForm.det_one_sub_diagonal_eq_koszul_trace`,
   `AutomorphicForm.peel_all_charpoly_of_disjoint_lifts`, and
   `AutomorphicForm.peeled_monic_and_degree`.
3. **Hypothesis-sharpness counterexamples**:
   `AutomorphicForm.exists_unramifiedEulerFactor_eq_zero_of_re_lt_one` and
   `AutomorphicForm.exists_not_unique_peel_of_nondisjoint_lifts`.

## Main declarations

- `AutomorphicForm.glOfAdicCompletion`, `AutomorphicForm.glOfCompletion`,
  `AutomorphicForm.localHyperspecialSubgroup`, `AutomorphicForm.diagonalGL`,
  `AutomorphicForm.fundamentalCoweightDiag`, `AutomorphicForm.sphericalDoubleCosetStab`,
  `AutomorphicForm.sphericalCosetTerm`, `AutomorphicForm.unramifiedSatakeInvPoly`,
  `AutomorphicForm.HasUnramifiedSatakeParameter`,
  `AutomorphicForm.unramifiedSatakeInvPoly_eq_of_hasUnramifiedSatakeParameter`,
  `AutomorphicForm.partialStandardLIdealCoeff`.
- `AutomorphicForm.odd_rank_hilbert_reciprocity_div_four`,
  `AutomorphicForm.vieta_koszul_alternating_trace`,
  `AutomorphicForm.det_one_sub_diagonal_eq_koszul_trace`,
  `AutomorphicForm.peel_all_charpoly_of_disjoint_lifts`,
  `AutomorphicForm.peeled_monic_and_degree`.
- `AutomorphicForm.exists_unramifiedEulerFactor_eq_zero_of_re_lt_one`,
  `AutomorphicForm.exists_not_unique_peel_of_nondisjoint_lifts`.

## Source clarifications

None.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators MatrixGroups NumberField nonZeroDivisors RestrictedProduct

open AutomorphicForm

namespace PaperLib.AutomorphicForm

/-! ### 1. Local Adelic Embeddings, Satake Uniqueness, and Characteristic-Polynomial Peeling -/

section LocalAdelicAndSatake

private def matLiftOfNonUnital (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) S :=
  1 + (M - 1).map e

private lemma matLiftOfNonUnital_one (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) :
    matLiftOfNonUnital n e 1 = 1 := by
  ext i j
  simp [matLiftOfNonUnital]

private lemma matLiftOfNonUnital_mul (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) (A B : Matrix (Fin n) (Fin n) R) :
    matLiftOfNonUnital n e (A * B) =
      matLiftOfNonUnital n e A * matLiftOfNonUnital n e B := by
  have hId : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by
    noncomm_ring
  have hId' : (1 + (A - 1).map e) * (1 + (B - 1).map e) =
      1 + ((A - 1).map e * (B - 1).map e + (A - 1).map e + (B - 1).map e) := by
    noncomm_ring
  rw [matLiftOfNonUnital, matLiftOfNonUnital, matLiftOfNonUnital, hId']
  congr 1
  ext i j
  rw [hId, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add, map_add]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private def glOfNonUnitalRingHom (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R →ₙ+* S) : GL (Fin n) R →* GL (Fin n) S where
  toFun g :=
    { val := matLiftOfNonUnital n e g.val
      inv := matLiftOfNonUnital n e (g⁻¹).val
      val_inv := by
        rw [← matLiftOfNonUnital_mul, Units.mul_inv, matLiftOfNonUnital_one]
      inv_val := by
        rw [← matLiftOfNonUnital_mul, Units.inv_mul, matLiftOfNonUnital_one] }
  map_one' := by
    apply Units.ext
    exact matLiftOfNonUnital_one n e
  map_mul' g h := by
    apply Units.ext
    exact matLiftOfNonUnital_mul n e g.val h.val

private lemma snd_ofAdic_apply_same (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v y).2 v = y := by
  change (@RestrictedProduct.mulSingle _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v y) v = y
  exact @RestrictedProduct.mulSingle_eq_same _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v y

private lemma snd_ofAdic_apply_of_ne (F : Type*) [Field F] [NumberField F]
    {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v) (y : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v y).2 w = 1 := by
  change (@RestrictedProduct.mulSingle _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v y) w = 1
  exact @RestrictedProduct.mulSingle_eq_of_ne _ _ _ _ (fun u ↦ u.adicCompletionIntegers F)
    (Classical.decEq _) _ _ v w y hw

private lemma snd_ofAdic_sub_one_self (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 v = x := by
  change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1)).2 v - 1 = x
  rw [snd_ofAdic_apply_same, add_sub_cancel_right]

private lemma snd_ofAdic_sub_one_of_ne (F : Type*) [Field F] [NumberField F]
    {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 w = 0 := by
  change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1)).2 w - 1 = 0
  rw [snd_ofAdic_apply_of_ne F hw, sub_self]

private lemma fst_ofAdic_sub_one (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).1 = 0 := by
  change (1 : InfiniteAdeleRing F) - 1 = 0
  exact sub_self 1

private def finitePlaceNonUnitalHom (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletion F →ₙ+* AdeleRing (𝓞 F) F where
  toFun x := AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1
  map_mul' x y := by
    refine Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x * y + 1) - 1).1 =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).1 *
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).1
      rw [fst_ofAdic_sub_one, fst_ofAdic_sub_one, fst_ofAdic_sub_one, mul_zero]
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x * y + 1) - 1).2 w =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 w *
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).2 w
      by_cases hw : w = v
      · subst hw
        rw [snd_ofAdic_sub_one_self, snd_ofAdic_sub_one_self, snd_ofAdic_sub_one_self]
      · rw [snd_ofAdic_sub_one_of_ne F hw, snd_ofAdic_sub_one_of_ne F hw,
          snd_ofAdic_sub_one_of_ne F hw, mul_zero]
  map_zero' := by
    refine Prod.ext (fst_ofAdic_sub_one F v 0) (FiniteAdeleRing.ext F fun w ↦ ?_)
    change (AdeleRing.ofAdicCompletion (𝓞 F) F v (0 + 1) - 1).2 w = 0
    by_cases hw : w = v
    · subst hw
      exact snd_ofAdic_sub_one_self F w 0
    · exact snd_ofAdic_sub_one_of_ne F hw 0
  map_add' x y := by
    refine Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + y + 1) - 1).1 =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).1 +
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).1
      rw [fst_ofAdic_sub_one, fst_ofAdic_sub_one, fst_ofAdic_sub_one, add_zero]
    · change (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + y + 1) - 1).2 w =
        (AdeleRing.ofAdicCompletion (𝓞 F) F v (x + 1) - 1).2 w +
          (AdeleRing.ofAdicCompletion (𝓞 F) F v (y + 1) - 1).2 w
      by_cases hw : w = v
      · subst hw
        rw [snd_ofAdic_sub_one_self, snd_ofAdic_sub_one_self, snd_ofAdic_sub_one_self]
      · rw [snd_ofAdic_sub_one_of_ne F hw, snd_ofAdic_sub_one_of_ne F hw,
          snd_ofAdic_sub_one_of_ne F hw, add_zero]

private lemma fst_ofComp_apply_same (F : Type*) [Field F] [NumberField F]
    (w : InfinitePlace F) (y : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w y).1 w = y := by
  classical
  change (InfiniteAdeleRing.ofCompletion w y) w = y
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same]

private lemma fst_ofComp_apply_of_ne (F : Type*) [Field F] [NumberField F]
    {w w' : InfinitePlace F} (hw : w' ≠ w) (y : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w y).1 w' = 1 := by
  classical
  change (InfiniteAdeleRing.ofCompletion w y) w' = 1
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_of_ne hw]

private lemma fst_ofComp_sub_one_self (F : Type*) [Field F] [NumberField F]
    (w : InfinitePlace F) (x : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).1 w = x := by
  change (AdeleRing.ofCompletion (𝓞 F) F w (x + 1)).1 w - 1 = x
  rw [fst_ofComp_apply_same, add_sub_cancel_right]

private lemma fst_ofComp_sub_one_of_ne (F : Type*) [Field F] [NumberField F]
    {w w' : InfinitePlace F} (hw : w' ≠ w) (x : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).1 w' = 0 := by
  change (AdeleRing.ofCompletion (𝓞 F) F w (x + 1)).1 w' - 1 = 0
  rw [fst_ofComp_apply_of_ne F hw, sub_self]

private lemma snd_ofComp_sub_one (F : Type*) [Field F] [NumberField F]
    (w : InfinitePlace F) (x : w.Completion) :
    (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).2 = 0 := by
  change (1 : FiniteAdeleRing (𝓞 F) F) - 1 = 0
  exact sub_self 1

private def infinitePlaceNonUnitalHom (F : Type*) [Field F] [NumberField F]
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
        rw [fst_ofComp_sub_one_self, fst_ofComp_sub_one_self, fst_ofComp_sub_one_self]
      · rw [fst_ofComp_sub_one_of_ne F hw, fst_ofComp_sub_one_of_ne F hw,
          fst_ofComp_sub_one_of_ne F hw, mul_zero]
    · change (AdeleRing.ofCompletion (𝓞 F) F w (x * y + 1) - 1).2 =
        (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).2 *
          (AdeleRing.ofCompletion (𝓞 F) F w (y + 1) - 1).2
      rw [snd_ofComp_sub_one, snd_ofComp_sub_one, snd_ofComp_sub_one, mul_zero]
  map_zero' := by
    refine Prod.ext (funext fun w' ↦ ?_) (snd_ofComp_sub_one F w 0)
    change (AdeleRing.ofCompletion (𝓞 F) F w (0 + 1) - 1).1 w' = 0
    by_cases hw : w' = w
    · subst hw
      exact fst_ofComp_sub_one_self F w' 0
    · exact fst_ofComp_sub_one_of_ne F hw 0
  map_add' x y := by
    refine Prod.ext (funext fun w' ↦ ?_) ?_
    · change (AdeleRing.ofCompletion (𝓞 F) F w (x + y + 1) - 1).1 w' =
        (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).1 w' +
          (AdeleRing.ofCompletion (𝓞 F) F w (y + 1) - 1).1 w'
      by_cases hw : w' = w
      · subst hw
        rw [fst_ofComp_sub_one_self, fst_ofComp_sub_one_self, fst_ofComp_sub_one_self]
      · rw [fst_ofComp_sub_one_of_ne F hw, fst_ofComp_sub_one_of_ne F hw,
          fst_ofComp_sub_one_of_ne F hw, add_zero]
    · change (AdeleRing.ofCompletion (𝓞 F) F w (x + y + 1) - 1).2 =
        (AdeleRing.ofCompletion (𝓞 F) F w (x + 1) - 1).2 +
          (AdeleRing.ofCompletion (𝓞 F) F w (y + 1) - 1).2
      rw [snd_ofComp_sub_one, snd_ofComp_sub_one, snd_ofComp_sub_one, add_zero]

section ExplicitField

variable (F : Type*) [Field F] [NumberField F]

/-- Canonical single-place group embedding $\mathrm{GL}_n(F_v) \to \mathrm{GL}_n(\mathbb{A}_F)$ at
a finite place $v$ of $F$, acting as $g$ at $v$ and as the identity matrix at all other places. -/
def glOfAdicCompletion (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    GL (Fin n) (v.adicCompletion F) →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  glOfNonUnitalRingHom n (finitePlaceNonUnitalHom F v)

/-- Coordinate characterization of `AutomorphicForm.glOfAdicCompletion`. -/
theorem glOfAdicCompletion_def (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin n) (v.adicCompletion F)) :
    (glOfAdicCompletion F n v g).val.map Prod.fst = 1 ∧
      (glOfAdicCompletion F n v g).val.map (fun a ↦ a.2 v) = g.val := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [Matrix.map_apply]
    change ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).1 +
      (AdeleRing.ofAdicCompletion (𝓞 F) F v ((g.val - 1) i j + 1) - 1).1 =
      (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) i j
    rw [fst_ofAdic_sub_one, add_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  · rw [Matrix.map_apply]
    change ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).2 v +
      (AdeleRing.ofAdicCompletion (𝓞 F) F v ((g.val - 1) i j + 1) - 1).2 v = g.val i j
    rw [snd_ofAdic_sub_one_self]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq]
      change (1 : v.adicCompletion F) + (g.val i i - 1) = g.val i i
      ring
    · rw [Matrix.one_apply_ne hij, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
      exact zero_add (g.val i j)

/-- Entrywise formula for `AutomorphicForm.glOfAdicCompletion`. -/
theorem glOfAdicCompletion_val_apply (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin n) (v.adicCompletion F)) (i j : Fin n) :
    (glOfAdicCompletion F n v g).val i j =
      (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j +
        (AdeleRing.ofAdicCompletion (𝓞 F) F v ((g.val - 1) i j + 1) - 1) := by
  rfl

/-- Away from $v$, `AutomorphicForm.glOfAdicCompletion` acts as the identity matrix. -/
theorem glOfAdicCompletion_val_snd_of_ne (n : ℕ) {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v)
    (g : GL (Fin n) (v.adicCompletion F)) :
    (glOfAdicCompletion F n v g).val.map (fun a ↦ a.2 w) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  change ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).2 w +
    (AdeleRing.ofAdicCompletion (𝓞 F) F v ((g.val - 1) i j + 1) - 1).2 w =
    (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j
  rw [snd_ofAdic_sub_one_of_ne F hw, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq]
    rfl
  · simp only [Matrix.one_apply_ne hij]
    rfl

/-- At rank $n = 1$, taking the determinant of `glOfAdicCompletion` recovers the standard local
idele embedding `IdeleGroup.ofAdicCompletion`. -/
@[simp, grind =]
theorem det_glOfAdicCompletion_one (v : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin 1) (v.adicCompletion F)) :
    Matrix.GeneralLinearGroup.det (glOfAdicCompletion F 1 v g) =
      IdeleGroup.ofAdicCompletion (𝓞 F) F v (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  change Matrix.det (glOfAdicCompletion F 1 v g).val =
    AdeleRing.ofAdicCompletion (𝓞 F) F v (Matrix.det g.val)
  rw [Matrix.det_fin_one, Matrix.det_fin_one]
  refine Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
  · change (1 : InfiniteAdeleRing F) +
      (AdeleRing.ofAdicCompletion (𝓞 F) F v (g.val 0 0 - 1 + 1) - 1).1 =
      (1 : InfiniteAdeleRing F)
    rw [fst_ofAdic_sub_one, add_zero]
  · change (1 : FiniteAdeleRing (𝓞 F) F) w +
      (AdeleRing.ofAdicCompletion (𝓞 F) F v (g.val 0 0 - 1 + 1) - 1).2 w =
      (AdeleRing.ofAdicCompletion (𝓞 F) F v (g.val 0 0)).2 w
    by_cases hw : w = v
    · subst hw
      rw [snd_ofAdic_sub_one_self, snd_ofAdic_apply_same]
      change (1 : w.adicCompletion F) + (g.val 0 0 - 1) = g.val 0 0
      ring
    · rw [snd_ofAdic_sub_one_of_ne F hw, add_zero, snd_ofAdic_apply_of_ne F hw]
      rfl

/-- Canonical single-place group embedding $\mathrm{GL}_n(F_w) \to \mathrm{GL}_n(\mathbb{A}_F)$ at
an archimedean place $w$ of $F$. -/
def glOfCompletion (n : ℕ) (w : InfinitePlace F) :
    GL (Fin n) w.Completion →* GL (Fin n) (AdeleRing (𝓞 F) F) :=
  glOfNonUnitalRingHom n (infinitePlaceNonUnitalHom F w)

/-- Coordinate characterization of `AutomorphicForm.glOfCompletion`. -/
theorem glOfCompletion_def (n : ℕ) (w : InfinitePlace F) (g : GL (Fin n) w.Completion) :
    (glOfCompletion F n w g).val.map (fun a ↦ a.1 w) = g.val ∧
      (glOfCompletion F n w g).val.map Prod.snd = 1 := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [Matrix.map_apply]
    change ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).1 w +
      (AdeleRing.ofCompletion (𝓞 F) F w ((g.val - 1) i j + 1) - 1).1 w = g.val i j
    rw [fst_ofComp_sub_one_self]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq]
      change (1 : w.Completion) + (g.val i i - 1) = g.val i i
      ring
    · rw [Matrix.one_apply_ne hij, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
      exact zero_add (g.val i j)
  · rw [Matrix.map_apply]
    change ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).2 +
      (AdeleRing.ofCompletion (𝓞 F) F w ((g.val - 1) i j + 1) - 1).2 =
      (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F)) i j
    rw [snd_ofComp_sub_one, add_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]

/-- Entrywise formula for `AutomorphicForm.glOfCompletion`. -/
theorem glOfCompletion_val_apply (n : ℕ) (w : InfinitePlace F)
    (g : GL (Fin n) w.Completion) (i j : Fin n) :
    (glOfCompletion F n w g).val i j =
      (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j +
        (AdeleRing.ofCompletion (𝓞 F) F w ((g.val - 1) i j + 1) - 1) := by
  rfl

/-- Away from $w$, `AutomorphicForm.glOfCompletion` acts as the identity matrix. -/
theorem glOfCompletion_val_fst_of_ne (n : ℕ) {w w' : InfinitePlace F} (hw : w' ≠ w)
    (g : GL (Fin n) w.Completion) :
    (glOfCompletion F n w g).val.map (fun a ↦ a.1 w') = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  change ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).1 w' +
    (AdeleRing.ofCompletion (𝓞 F) F w ((g.val - 1) i j + 1) - 1).1 w' =
    (1 : Matrix (Fin n) (Fin n) w'.Completion) i j
  rw [fst_ofComp_sub_one_of_ne F hw, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq]
    rfl
  · simp only [Matrix.one_apply_ne hij]
    rfl

/-- At rank $n = 1$, taking the determinant of `glOfCompletion` recovers the standard archimedean
idele embedding `IdeleGroup.ofCompletion`. -/
@[simp, grind =]
theorem det_glOfCompletion_one (w : InfinitePlace F) (g : GL (Fin 1) w.Completion) :
    Matrix.GeneralLinearGroup.det (glOfCompletion F 1 w g) =
      IdeleGroup.ofCompletion (𝓞 F) F w (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  change Matrix.det (glOfCompletion F 1 w g).val =
    AdeleRing.ofCompletion (𝓞 F) F w (Matrix.det g.val)
  rw [Matrix.det_fin_one, Matrix.det_fin_one]
  refine Prod.ext (funext fun w' ↦ ?_) ?_
  · change (1 : w'.Completion) +
      (AdeleRing.ofCompletion (𝓞 F) F w (g.val 0 0 - 1 + 1) - 1).1 w' =
      (AdeleRing.ofCompletion (𝓞 F) F w (g.val 0 0)).1 w'
    by_cases hw : w' = w
    · subst hw
      rw [fst_ofComp_sub_one_self, fst_ofComp_apply_same]
      ring
    · rw [fst_ofComp_sub_one_of_ne F hw, add_zero, fst_ofComp_apply_of_ne F hw]
  · change (1 : FiniteAdeleRing (𝓞 F) F) +
      (AdeleRing.ofCompletion (𝓞 F) F w (g.val 0 0 - 1 + 1) - 1).2 =
      (1 : FiniteAdeleRing (𝓞 F) F)
    rw [snd_ofComp_sub_one, add_zero]

/-- Hyperspecial maximal compact subgroup $K_v = \mathrm{GL}_n(\mathcal{O}_{F_v}) \le
\mathrm{GL}_n(F_v)$ at a finite place $v$ of $F$. -/
def localHyperspecialSubgroup (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup (GL (Fin n) (v.adicCompletion F)) :=
  (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range

theorem localHyperspecialSubgroup_def (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    localHyperspecialSubgroup F n v =
      (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range := by
  rfl

end ExplicitField

/-- Diagonal matrix in $\mathrm{GL}_n(R)$ built from a tuple of units
$d : \mathrm{Fin}\,n \to R^\times$. -/
def diagonalGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal (fun i ↦ (d i : R))
  inv := Matrix.diagonal (fun i ↦ ((d i)⁻¹ : Rˣ))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp

@[simp, grind =]
theorem coe_diagonalGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (diagonalGL d : Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun i ↦ (d i : R)) := by
  rfl

/-- Diagonal coweight matrix $\mathrm{diag}(\varpi_v^{[r]}, 1^{[n - r]}) \in \mathrm{GL}_n(F_v)$
associated to a local uniformizer $\varpi_v \in F_v^\times$ and $r \in \mathbb{N}$. -/
def fundamentalCoweightDiag {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) : GL (Fin n) (v.adicCompletion F) :=
  diagonalGL (fun i : Fin n ↦ if i.1 < r then ϖ else 1)

@[simp, grind =]
theorem coe_fundamentalCoweightDiag {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) :
    (fundamentalCoweightDiag (n := n) ϖ r : Matrix (Fin n) (Fin n) (v.adicCompletion F)) =
      Matrix.diagonal (fun i : Fin n ↦
        ((if i.1 < r then ϖ else 1 : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by
  rfl

/-- Stabilizer subgroup $K_v \cap t_r K_v t_r^{-1} \le K_v$ parametrizing the left-$K_v$-cosets in
the spherical double coset $K_v t_r K_v = \bigsqcup_{u \in K_v / H_r} u t_r K_v$. -/
def sphericalDoubleCosetStab (F : Type*) [Field F] [NumberField F]
    (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) :
    Subgroup (localHyperspecialSubgroup F n v) where
  carrier :=
    { u | (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * u.1 *
      fundamentalCoweightDiag (n := n) ϖ r ∈ localHyperspecialSubgroup F n v }
  mul_mem' {a b} ha hb := by
    have hmul : (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1 * b.1) *
        fundamentalCoweightDiag (n := n) ϖ r =
        ((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * a.1 *
          fundamentalCoweightDiag (n := n) ϖ r) *
        ((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * b.1 *
          fundamentalCoweightDiag (n := n) ϖ r) := by
      group
    change (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1 * b.1) *
      fundamentalCoweightDiag (n := n) ϖ r ∈ localHyperspecialSubgroup F n v
    rw [hmul]
    exact Subgroup.mul_mem _ ha hb
  one_mem' := by
    simp
  inv_mem' {a} ha := by
    have hinv : (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1)⁻¹ *
        fundamentalCoweightDiag (n := n) ϖ r =
        ((fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * a.1 *
          fundamentalCoweightDiag (n := n) ϖ r)⁻¹ := by
      group
    change (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * (a.1)⁻¹ *
      fundamentalCoweightDiag (n := n) ϖ r ∈ localHyperspecialSubgroup F n v
    rw [hinv]
    exact Subgroup.inv_mem _ ha

theorem mem_sphericalDoubleCosetStab_iff {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)} (ϖ : (v.adicCompletion F)ˣ) (r : ℕ)
    (u : localHyperspecialSubgroup F n v) :
    u ∈ sphericalDoubleCosetStab F n v ϖ r ↔
      (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * u.1 *
        fundamentalCoweightDiag (n := n) ϖ r ∈ localHyperspecialSubgroup F n v := by
  rfl

/-- Canonical choice-free left-coset evaluation $u H_r \mapsto \pi(\iota_v(u t_r)) x_0$ on
$K_v / (K_v \cap t_r K_v t_r^{-1})$ for a $K_v$-invariant vector $x_0 \in H$. -/
def sphericalCosetTerm {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H)
    (locHom : GL (Fin n) (v.adicCompletion F) →* G)
    (x₀ : H)
    (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (locHom k) x₀ = x₀)
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) :
    localHyperspecialSubgroup F n v ⧸ sphericalDoubleCosetStab F n v ϖ r → H :=
  Quotient.lift
    (fun u : localHyperspecialSubgroup F n v ↦
      π (locHom (u.1 * fundamentalCoweightDiag (n := n) ϖ r)) x₀)
    (fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ sphericalDoubleCosetStab F n v ϖ r :=
        QuotientGroup.leftRel_apply.mp hab
      set k' := (fundamentalCoweightDiag (n := n) ϖ r)⁻¹ * ((a.1)⁻¹ * b.1) *
        fundamentalCoweightDiag (n := n) ϖ r
      have hk' : k' ∈ localHyperspecialSubgroup F n v := hmem
      have hbeq : b.1 * fundamentalCoweightDiag (n := n) ϖ r =
          (a.1 * fundamentalCoweightDiag (n := n) ϖ r) * k' := by
        dsimp only [k']
        group
      symm
      calc
        π (locHom (b.1 * fundamentalCoweightDiag (n := n) ϖ r)) x₀
            = π (locHom ((a.1 * fundamentalCoweightDiag (n := n) ϖ r) * k')) x₀ := by
              rw [hbeq]
        _ = π (locHom (a.1 * fundamentalCoweightDiag (n := n) ϖ r)) (π (locHom k') x₀) := by
              rw [map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        _ = π (locHom (a.1 * fundamentalCoweightDiag (n := n) ϖ r)) x₀ := by
              rw [hinv k' hk'])

@[simp, grind =]
theorem sphericalCosetTerm_mk {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H)
    (locHom : GL (Fin n) (v.adicCompletion F) →* G)
    (x₀ : H)
    (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (locHom k) x₀ = x₀)
    (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) (u : localHyperspecialSubgroup F n v) :
    sphericalCosetTerm π locHom x₀ hinv ϖ r
        (Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F n v ϖ r)) u) =
      π (locHom (u.1 * fundamentalCoweightDiag (n := n) ϖ r)) x₀ := by
  rfl

/-- Standard degree-$n$ inverse Satake polynomial $\prod_{j : \mathrm{Fin}\,n} (1 - \alpha_j X) \in
\mathbb{C}[X]$ of a Satake tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$. -/
def unramifiedSatakeInvPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] :=
  ∏ j : Fin n, (1 - C (α j) * X)

theorem unramifiedSatakeInvPoly_def {n : ℕ} (α : Fin n → ℂ) :
    unramifiedSatakeInvPoly α = ∏ j : Fin n, (1 - C (α j) * X) := by
  rfl

@[simp, grind =]
theorem eval_zero_unramifiedSatakeInvPoly {n : ℕ} (α : Fin n → ℂ) :
    (unramifiedSatakeInvPoly α).eval 0 = 1 := by
  simp [unramifiedSatakeInvPoly_def, Polynomial.eval_prod]

/-- Expansion of `unramifiedSatakeInvPoly α` in terms of elementary symmetric polynomials
`MvPolynomial.esymm`. -/
theorem coeff_unramifiedSatakeInvPoly {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    (unramifiedSatakeInvPoly α).coeff m =
      (-1 : ℂ) ^ m * MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) ℂ m) := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ j ∈ s, -(C (α j) * X)) =
        C ((-1 : ℂ) ^ s.card * ∏ j ∈ s, α j) * X ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, ih, Finset.card_insert_of_notMem hat,
        Finset.prod_insert hat, pow_succ', pow_succ']
      have hc : C ((-1 : ℂ) * (-1 : ℂ) ^ t.card * (α a * ∏ x ∈ t, α x)) =
          -C (α a) * C ((-1 : ℂ) ^ t.card * ∏ j ∈ t, α j) := by
        rw [← C_neg, ← map_mul]
        congr 1
        ring
      rw [hc]
      ring
  have hexp : unramifiedSatakeInvPoly α =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        C ((-1 : ℂ) ^ s.card * ∏ j ∈ s, α j) * X ^ s.card := by
    rw [unramifiedSatakeInvPoly_def]
    have h1 : (∏ j : Fin n, (1 - C (α j) * X)) =
        ∏ j ∈ (Finset.univ : Finset (Fin n)), (-(C (α j) * X) + 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, hprod s]
  rw [hexp, Polynomial.finsetSum_coeff]
  have hterm : ∀ s : Finset (Fin n),
      (C ((-1 : ℂ) ^ s.card * ∏ j ∈ s, α j) * X ^ s.card).coeff m =
        if s.card = m then (-1 : ℂ) ^ m * ∏ j ∈ s, α j else 0 := by
    intro s
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hs : m = s.card
    · subst hs
      simp
    · have hne : s.card ≠ m := fun h ↦ hs h.symm
      simp [hs, hne]
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, ← Finset.mul_sum,
    MvPolynomial.esymm, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp

section FieldImplicit

variable {F : Type*} [Field F] [NumberField F]

/-- Canonical predicate asserting that an adelic $\mathrm{GL}_n(\mathbb{A}_F)$-representation $\pi$
is unramified at a finite place $v$ with Satake parameter tuple $\alpha : \mathrm{Fin}\,n \to
\mathbb{C}^\times$: there exists a nonzero $K_v$-invariant vector $x_0 \in H$ on which every
fundamental coweight spherical Hecke operator $K_v \mathrm{diag}(\varpi_v^{[r]}, 1^{[n-r]}) K_v$
($1 \le r \le n$) acts via `sphericalCosetTerm` with Tamagawa–Satake eigenvalue
$q_v^{r(n - r)/2} e_r(\alpha_0, \dots, \alpha_{n - 1})$. -/
def HasUnramifiedSatakeParameter {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂˣ) : Prop :=
  ∃ (x₀ : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀),
    x₀ ≠ 0 ∧
    ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin n,
        ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
            sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
          (@Finset.univ (localHyperspecialSubgroup F n v ⧸
              sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
            (@Fintype.ofFinite _ hfin)).sum
            (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1)) =
            (((Ideal.absNorm v.asIdeal : ℂ) ^
              ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
              MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀

theorem hasUnramifiedSatakeParameter_iff {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂˣ) :
    HasUnramifiedSatakeParameter π v α ↔
      ∃ (x₀ : H)
          (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀),
        x₀ ≠ 0 ∧
        ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin n,
            ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
              (@Finset.univ (localHyperspecialSubgroup F n v ⧸
                  sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
                (@Fintype.ofFinite _ hfin)).sum
                (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1)) =
                (((Ideal.absNorm v.asIdeal : ℂ) ^
                  ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀ := by
  rfl

/-- **Uniqueness of the Unramified Satake Polynomial (under standard Lean axioms)**: whenever the
$K_v$-invariant subspace of $\pi$ is at most one-dimensional, `HasUnramifiedSatakeParameter`
uniquely determines the inverse Satake polynomial `unramifiedSatakeInvPoly`. -/
theorem unramifiedSatakeInvPoly_eq_of_hasUnramifiedSatakeParameter {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (v : HeightOneSpectrum (𝓞 F))
    (hmult1 : ∀ x y : H,
      (∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x) →
      (∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) y = y) →
      x ≠ 0 → ∃ c : ℂ, y = c • x)
    {α β : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α)
    (hβ : HasUnramifiedSatakeParameter π v β) :
    unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ)) := by
  obtain ⟨x₀, hinv₀, hx₀, heig₀⟩ := hα
  obtain ⟨y₀, hinv₁, hy₀, heig₁⟩ := hβ
  obtain ⟨c, rfl⟩ := hmult1 x₀ y₀ hinv₀ hinv₁ hx₀
  have hc0 : c ≠ 0 := by
    intro h0
    exact hy₀ (by simp [h0])
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  ext m
  rw [coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hmn : m ≤ n
    · let k : Fin n := ⟨m - 1, by omega⟩
      have hk : k.1 + 1 = m := by
        dsimp [k]
        omega
      obtain ⟨hfin₀, h₀⟩ := heig₀ ϖ hϖ k
      obtain ⟨hfin₁, h₁⟩ := heig₁ ϖ hϖ k
      have hfintype : @Fintype.ofFinite _ hfin₀ = @Fintype.ofFinite _ hfin₁ :=
        Subsingleton.elim _ _
      rw [← hfintype] at h₁
      have hterm_smul : ∀ q : localHyperspecialSubgroup F n v ⧸
          sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
          sphericalCosetTerm π (glOfAdicCompletion F n v) (c • x₀) hinv₁ ϖ (k.1 + 1) q =
            c • sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv₀ ϖ (k.1 + 1) q := by
        intro q
        obtain ⟨u, rfl⟩ := Quotient.exists_rep q
        exact ContinuousLinearMap.map_smul _ c x₀
      have hsum_smul :
          (@Finset.univ _ (@Fintype.ofFinite _ hfin₀)).sum
            (sphericalCosetTerm π (glOfAdicCompletion F n v) (c • x₀) hinv₁ ϖ (k.1 + 1)) =
          c • (@Finset.univ _ (@Fintype.ofFinite _ hfin₀)).sum
            (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv₀ ϖ (k.1 + 1)) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ hterm_smul q
      rw [hsum_smul, h₀, smul_smul] at h₁
      have hscalar_eq : c * (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) =
          (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (β j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) * c := by
        have hsub : (c * (((Ideal.absNorm v.asIdeal : ℂ) ^
              ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
              MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) -
            (((Ideal.absNorm v.asIdeal : ℂ) ^
              ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
              MvPolynomial.aeval (fun j : Fin n ↦ (β j : ℂ))
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) * c) • x₀ = 0 := by
          rw [sub_smul, h₁, smul_smul, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx₀)
      have hq0 : (Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl v.natCast_absNorm_ne_zero)
      have hesymm : MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
            (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1)) =
          MvPolynomial.aeval (fun j : Fin n ↦ (β j : ℂ))
            (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1)) := by
        apply mul_left_cancel₀ hq0
        apply mul_right_cancel₀ hc0
        linear_combination hscalar_eq
      rw [← hk, hesymm]
    · have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by
          rw [Finset.card_univ, Fintype.card_fin]
          omega)
      simp [MvPolynomial.esymm, hemp]

/-- Unramified partial standard $L$-series ideal arithmetic function outside a finite set $S$ of
finite places, defined via `AutomorphicForm.unramifiedRankinCoeff` on nonzero integral ideals
`(Ideal (𝓞 F))⁰` so that its Euler factor at $v \notin S$ is
$\prod_{j : \mathrm{Fin}\,n} (1 - \alpha_{v, j} N(v)^{-s})^{-1}$ and at $v \in S$ is $1$. -/
def partialStandardLIdealCoeff {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) : IdealArithmeticFunction F :=
  fun I ↦
    unramifiedRankinCoeff
      (fun v : HeightOneSpectrum (𝓞 F) ↦
        @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j : Fin n ↦ (α v j : ℂ)))
      (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
      (I : Ideal (𝓞 F))

theorem partialStandardLIdealCoeff_apply {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) (I : (Ideal (𝓞 F))⁰) :
    partialStandardLIdealCoeff S α I =
      unramifiedRankinCoeff
        (fun v : HeightOneSpectrum (𝓞 F) ↦
          @ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j : Fin n ↦ (α v j : ℂ)))
        (fun _ : HeightOneSpectrum (𝓞 F) ↦ fun _ : Fin 1 ↦ (1 : ℂ))
        (I : Ideal (𝓞 F)) := by
  rfl

end FieldImplicit

/-- **Odd-Rank Hilbert Reciprocity Parity**: for odd rank $n$, the cardinality $2(n - 1)$ of the
conjugation-stable complement of a marked complex embedding is divisible by $4$. -/
theorem odd_rank_hilbert_reciprocity_div_four {n : ℕ} (hn : Odd n) :
    4 ∣ 2 * (n - 1) := by
  rcases hn with ⟨k, rfl⟩
  exact ⟨k, by omega⟩

/-- **Koszul–Lefschetz Alternating Trace Identity**: over any commutative ring $R$, the alternating
sum of elementary symmetric products over all subsets $s \subseteq \iota$ equals
$\prod_{i : \iota} (1 - \lambda_i)$. -/
theorem vieta_koszul_alternating_trace {ι R : Type*} [Fintype ι] [CommRing R]
    (lam : ι → R) :
    (∑ s : Finset ι, (-1 : R) ^ s.card * ∏ i ∈ s, lam i) = ∏ i : ι, (1 - lam i) := by
  classical
  have h1 : (∏ i : ι, (1 - lam i)) = ∏ i ∈ (Finset.univ : Finset ι), ((-lam i) + (1 : R)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hneg : (∏ i ∈ s, -lam i) = (-1 : R) ^ s.card * ∏ i ∈ s, lam i := by
    calc (∏ i ∈ s, -lam i)
        = ∏ i ∈ s, ((-1 : R) * lam i) := Finset.prod_congr rfl fun i _ ↦ by ring
      _ = (∏ _i ∈ s, (-1 : R)) * ∏ i ∈ s, lam i := Finset.prod_mul_distrib
      _ = (-1 : R) ^ s.card * ∏ i ∈ s, lam i := by rw [Finset.prod_const]
  rw [hneg, Finset.prod_const_one, mul_one]

/-- Matrix form of the Koszul–Lefschetz alternating trace identity for
$\det(1 - \mathrm{diag}(\lambda))$. -/
theorem det_one_sub_diagonal_eq_koszul_trace {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (lam : ι → R) :
    Matrix.det (1 - Matrix.diagonal lam) =
      ∑ s : Finset ι, (-1 : R) ^ s.card * ∏ i ∈ s, lam i := by
  have hmat : (1 - Matrix.diagonal lam : Matrix ι ι R) = Matrix.diagonal (fun i ↦ 1 - lam i) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  rw [hmat, Matrix.det_diagonal, vieta_koszul_alternating_trace]

private lemma peel_linear_factor_of_cross_mul {K : Type*} [Field K]
    {P₁ P₂ Q₂ : Polynomial K} {a : K}
    (hcross : P₁ * Q₂ = P₂ * (X - C a)) (ha : Q₂.eval a ≠ 0) :
    (X - C a) ∣ P₁ := by
  have hev := congrArg (Polynomial.eval a) hcross
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, mul_zero] at hev
  exact Polynomial.dvd_iff_isRoot.2 ((mul_eq_zero.1 hev).resolve_right ha)

private lemma peel_list_charpoly_of_disjoint_lifts {K : Type*} [Field K]
    (l₁ l₂ : List K) (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y)
    (P₁ P₂ : Polynomial K)
    (hcross : P₁ * (l₂.map (fun y ↦ X - C y)).prod = P₂ * (l₁.map (fun x ↦ X - C x)).prod) :
    ∃! Pπ : Polynomial K,
      P₁ = Pπ * (l₁.map (fun x ↦ X - C x)).prod ∧
      P₂ = Pπ * (l₂.map (fun y ↦ X - C y)).prod := by
  induction l₁ generalizing P₁ with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at hcross ⊢
    refine ⟨P₁, ⟨rfl, hcross.symm⟩, ?_⟩
    rintro P' ⟨h1, -⟩
    exact h1.symm
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hcross ⊢
    have hQ₂_eval : ((l₂.map (fun y ↦ X - C y)).prod).eval x ≠ 0 := by
      rw [Polynomial.eval_list_prod]
      refine List.prod_ne_zero ?_
      intro hmem
      rcases List.mem_map.1 hmem with ⟨p, hp, hp0⟩
      rcases List.mem_map.1 hp with ⟨y, hy, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp0
      exact hdisj x List.mem_cons_self y hy (sub_eq_zero.1 hp0)
    have hcross' :
        P₁ * (l₂.map (fun y ↦ X - C y)).prod =
          (P₂ * (xs.map (fun z ↦ X - C z)).prod) * (X - C x) := by
      rw [hcross]
      ring
    rcases peel_linear_factor_of_cross_mul hcross' hQ₂_eval with ⟨R, hR⟩
    have hRcross :
        R * (l₂.map (fun y ↦ X - C y)).prod = P₂ * (xs.map (fun z ↦ X - C z)).prod := by
      have hmul :
          (X - C x) * (R * (l₂.map (fun y ↦ X - C y)).prod) =
            (X - C x) * (P₂ * (xs.map (fun z ↦ X - C z)).prod) := by
        calc (X - C x) * (R * (l₂.map (fun y ↦ X - C y)).prod)
            = ((X - C x) * R) * (l₂.map (fun y ↦ X - C y)).prod := by ring
          _ = P₁ * (l₂.map (fun y ↦ X - C y)).prod := by rw [← hR]
          _ = P₂ * ((X - C x) * (xs.map (fun z ↦ X - C z)).prod) := hcross
          _ = (X - C x) * (P₂ * (xs.map (fun z ↦ X - C z)).prod) := by ring
      exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero x) hmul
    have hdisj_xs : ∀ z ∈ xs, ∀ y ∈ l₂, z ≠ y :=
      fun z hz y hy ↦ hdisj z (List.mem_cons_of_mem x hz) y hy
    rcases ih hdisj_xs R hRcross with ⟨Pπ, ⟨hR_eq, hP₂_eq⟩, huniq⟩
    refine ⟨Pπ, ⟨?_, hP₂_eq⟩, ?_⟩
    · rw [hR, hR_eq]
      ring
    · rintro P' ⟨h1, h2⟩
      apply huniq P'
      refine ⟨?_, h2⟩
      have hmul : (X - C x) * R = (X - C x) * (P' * (xs.map (fun z ↦ X - C z)).prod) := by
        calc (X - C x) * R = P₁ := hR.symm
          _ = P' * ((X - C x) * (xs.map (fun z ↦ X - C z)).prod) := h1
          _ = (X - C x) * (P' * (xs.map (fun z ↦ X - C z)).prod) := by ring
      exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero x) hmul

/-- **Even-to-Odd Characteristic-Polynomial Subtraction**: given two lifted characteristic
polynomials $P_1, P_2 \in K[X]$ and two disjoint $t$-tuples $a, a' : \mathrm{Fin}\,t \to K$
satisfying $P_1 \prod_j (X - a'_j) = P_2 \prod_i (X - a_i)$, there exists a unique peeled polynomial
$P_\pi \in K[X]$ factoring both lifts. -/
theorem peel_all_charpoly_of_disjoint_lifts {K : Type*} [Field K] {t : ℕ}
    (a a' : Fin t → K) (hdisj : ∀ i j, a i ≠ a' j)
    (P₁ P₂ : Polynomial K)
    (hcross : P₁ * (∏ j : Fin t, (X - C (a' j))) = P₂ * (∏ i : Fin t, (X - C (a i)))) :
    ∃! Pπ : Polynomial K,
      P₁ = Pπ * (∏ i : Fin t, (X - C (a i))) ∧
      P₂ = Pπ * (∏ j : Fin t, (X - C (a' j))) := by
  have hprod1 : ((List.ofFn a).map (fun x ↦ X - C x)).prod = ∏ i : Fin t, (X - C (a i)) := by
    rw [List.map_ofFn]
    simpa [Function.comp_def] using (List.prod_ofFn (f := fun i ↦ X - C (a i)))
  have hprod2 : ((List.ofFn a').map (fun y ↦ X - C y)).prod = ∏ j : Fin t, (X - C (a' j)) := by
    rw [List.map_ofFn]
    simpa [Function.comp_def] using (List.prod_ofFn (f := fun j ↦ X - C (a' j)))
  rw [← hprod1, ← hprod2] at hcross ⊢
  refine peel_list_charpoly_of_disjoint_lifts (List.ofFn a) (List.ofFn a') ?_ P₁ P₂ hcross
  intro x hx y hy
  rcases List.mem_ofFn.1 hx with ⟨i, rfl⟩
  rcases List.mem_ofFn.1 hy with ⟨j, rfl⟩
  exact hdisj i j

/-- The peeled polynomial $P_\pi$ from `peel_all_charpoly_of_disjoint_lifts` is monic of degree $n$
whenever $P_1$ is monic of degree $n + t$. -/
theorem peeled_monic_and_degree {K : Type*} [Field K] {n t : ℕ}
    (a : Fin t → K) {P₁ Pπ : Polynomial K}
    (hP₁_monic : P₁.Monic) (hP₁_deg : P₁.natDegree = n + t)
    (hfac : P₁ = Pπ * ∏ i : Fin t, (X - C (a i))) :
    Pπ.Monic ∧ Pπ.natDegree = n := by
  have hQ_monic : (∏ i : Fin t, (X - C (a i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (a i)
  have hQ_ne : (∏ i : Fin t, (X - C (a i))) ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : (∏ i : Fin t, (X - C (a i))).natDegree = t := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (a i)]
    simp
  have hPπ_ne : Pπ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfac
    exact hP₁_monic.ne_zero hfac
  have hPπ_monic : Pπ.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hfac
    rw [hP₁_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, mul_one] at hlc
    exact hlc.symm
  have hdeg : P₁.natDegree = Pπ.natDegree + (∏ i : Fin t, (X - C (a i))).natDegree := by
    rw [hfac, Polynomial.natDegree_mul hPπ_ne hQ_ne]
  exact ⟨hPπ_monic, by omega⟩

end LocalAdelicAndSatake

/-! ### 2. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness of `1 ≤ s.re` for Unramified Euler Factors (under standard Lean axioms)**: inside
the open half-plane $\mathrm{Re}(s) < 1$ (specifically at $s = 0$), every local unramified inverse
Euler factor $1 - \alpha N(v)^{-s}$ at $\alpha = 1$ ($|\alpha| = 1$) vanishes identically. -/
theorem exists_unramifiedEulerFactor_eq_zero_of_re_lt_one
    (F : Type*) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (α : ℂˣ) (s : ℂ),
      ‖(α : ℂ)‖ = 1 ∧
      s.re < 1 ∧
      (unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ (α : ℂ))).eval
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) = 0 := by
  refine ⟨1, 0, by simp, by norm_num, ?_⟩
  simp [unramifiedSatakeInvPoly_def]

/-- **Sharpness of Lift Disjointness in Characteristic-Polynomial Peeling (under standard Lean
axioms)**: when the auxiliary shift tuples $a, a'$ overlap ($a = a' = 0$), $P_1 = P_2 = 1$ satisfies
$P_1 \cdot X = P_2 \cdot X$ yet admits no common peeled factor $P_\pi \in \mathbb{Q}[X]$ with
$1 = P_\pi \cdot X$, refuting `peel_all_charpoly_of_disjoint_lifts` when `hdisj` is omitted. -/
theorem exists_not_unique_peel_of_nondisjoint_lifts :
    ∃ (a a' : Fin 1 → ℚ) (P₁ P₂ : ℚ[X]),
      P₁ * (∏ j : Fin 1, (X - C (a' j))) = P₂ * (∏ i : Fin 1, (X - C (a i))) ∧
      ¬ ∃! Pπ : ℚ[X],
        P₁ = Pπ * (∏ i : Fin 1, (X - C (a i))) ∧
        P₂ = Pπ * (∏ j : Fin 1, (X - C (a' j))) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, 1, 1, rfl, ?_⟩
  rintro ⟨Pπ, ⟨h1, -⟩, -⟩
  have hev := congrArg (Polynomial.eval (0 : ℚ)) h1
  simp at hev

end SharpnessCounterexamples

end PaperLib.AutomorphicForm
