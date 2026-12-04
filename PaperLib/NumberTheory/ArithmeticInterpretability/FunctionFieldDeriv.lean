/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldOrder

/-!
# Function-Field Derivations, Kernel Characterization, and Mason–Stothers

Building on the divisor/height theory in `FunctionFieldOrder.lean`, this module constructs the
canonical `F`-derivation `ffDeriv` on a finite separable function field `L / F(X)` over an
algebraically closed constant field `F`, derives the Mason–Stothers height bound for `S`-units,
and characterizes the kernel of `ffDeriv` in characteristic `0` and characteristic `p > 0`.
-/

public section
noncomputable section

open Polynomial RatFunc IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Polynomial RatFunc

namespace FunctionField

section RatFuncDeriv

variable (F : Type*) [Field F]

/-- Quotient-rule formula for the derivative on `F⟮X⟯`. -/
private def ratFuncDerivFun (h : F⟮X⟯) : F⟮X⟯ :=
  (algebraMap F[X] F⟮X⟯ (Polynomial.derivative h.num) * algebraMap F[X] F⟮X⟯ h.denom -
    algebraMap F[X] F⟮X⟯ h.num * algebraMap F[X] F⟮X⟯ (Polynomial.derivative h.denom)) /
    (algebraMap F[X] F⟮X⟯ h.denom) ^ 2

private lemma ratFuncDerivFun_div {p q : F[X]} (hq : q ≠ 0) :
    ratFuncDerivFun F (algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ q) =
      (algebraMap F[X] F⟮X⟯ (Polynomial.derivative p) * algebraMap F[X] F⟮X⟯ q -
        algebraMap F[X] F⟮X⟯ p * algebraMap F[X] F⟮X⟯ (Polynomial.derivative q)) /
        (algebraMap F[X] F⟮X⟯ q) ^ 2 := by
  set h : F⟮X⟯ := algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ q
  have hqK : algebraMap F[X] F⟮X⟯ q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hq
  have hd0 : h.denom ≠ 0 := RatFunc.denom_ne_zero h
  have hdK : algebraMap F[X] F⟮X⟯ h.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hd0
  have heqK : algebraMap F[X] F⟮X⟯ (p * h.denom) = algebraMap F[X] F⟮X⟯ (h.num * q) := by
    have hnd : algebraMap F[X] F⟮X⟯ h.num / algebraMap F[X] F⟮X⟯ h.denom =
        algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ q := RatFunc.num_div_denom h
    rw [div_eq_div_iff hdK hqK] at hnd
    rw [map_mul, map_mul, hnd]
  have hpoly : p * h.denom = h.num * q := IsFractionRing.injective F[X] F⟮X⟯ heqK
  have hder : Polynomial.derivative p * h.denom + p * Polynomial.derivative h.denom =
      Polynomial.derivative h.num * q + h.num * Polynomial.derivative q := by
    have := congrArg Polynomial.derivative hpoly
    simpa only [Polynomial.derivative_mul] using this
  have hderK :
      algebraMap F[X] F⟮X⟯ (Polynomial.derivative p) * algebraMap F[X] F⟮X⟯ h.denom +
        algebraMap F[X] F⟮X⟯ p * algebraMap F[X] F⟮X⟯ (Polynomial.derivative h.denom) =
      algebraMap F[X] F⟮X⟯ (Polynomial.derivative h.num) * algebraMap F[X] F⟮X⟯ q +
        algebraMap F[X] F⟮X⟯ h.num * algebraMap F[X] F⟮X⟯ (Polynomial.derivative q) := by
    simpa only [map_add, map_mul] using congrArg (algebraMap F[X] F⟮X⟯) hder
  have hpolyK : algebraMap F[X] F⟮X⟯ p * algebraMap F[X] F⟮X⟯ h.denom =
      algebraMap F[X] F⟮X⟯ h.num * algebraMap F[X] F⟮X⟯ q := by
    simpa only [map_mul] using heqK
  change (algebraMap F[X] F⟮X⟯ (Polynomial.derivative h.num) * algebraMap F[X] F⟮X⟯ h.denom -
      algebraMap F[X] F⟮X⟯ h.num * algebraMap F[X] F⟮X⟯ (Polynomial.derivative h.denom)) /
      (algebraMap F[X] F⟮X⟯ h.denom) ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hdK) (pow_ne_zero 2 hqK)]
  linear_combination
    algebraMap F[X] F⟮X⟯ q * algebraMap F[X] F⟮X⟯ h.denom * (-hderK) +
    (algebraMap F[X] F⟮X⟯ q * algebraMap F[X] F⟮X⟯ (Polynomial.derivative h.denom) +
      algebraMap F[X] F⟮X⟯ h.denom * algebraMap F[X] F⟮X⟯ (Polynomial.derivative q)) * hpolyK

private lemma ratFuncDerivFun_add (a b : F⟮X⟯) :
    ratFuncDerivFun F (a + b) = ratFuncDerivFun F a + ratFuncDerivFun F b := by
  set p₁ := a.num
  set q₁ := a.denom
  set p₂ := b.num
  set q₂ := b.denom
  have ha : a = algebraMap F[X] F⟮X⟯ p₁ / algebraMap F[X] F⟮X⟯ q₁ :=
    (RatFunc.num_div_denom a).symm
  have hb : b = algebraMap F[X] F⟮X⟯ p₂ / algebraMap F[X] F⟮X⟯ q₂ :=
    (RatFunc.num_div_denom b).symm
  have hda : q₁ ≠ 0 := RatFunc.denom_ne_zero a
  have hdb : q₂ ≠ 0 := RatFunc.denom_ne_zero b
  have hdaK : algebraMap F[X] F⟮X⟯ q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hda
  have hdbK : algebraMap F[X] F⟮X⟯ q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hdb
  have hab : a + b = algebraMap F[X] F⟮X⟯ (p₁ * q₂ + p₂ * q₁) /
      algebraMap F[X] F⟮X⟯ (q₁ * q₂) := by
    rw [ha, hb, div_add_div _ _ hdaK hdbK, map_add, map_mul, map_mul, map_mul]
    ring
  rw [hab, ratFuncDerivFun_div F (mul_ne_zero hda hdb)]
  rw [ha, hb, ratFuncDerivFun_div F hda, ratFuncDerivFun_div F hdb]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hdaK, hdbK]
  ring

private lemma ratFuncDerivFun_smul (c : F) (a : F⟮X⟯) :
    ratFuncDerivFun F (c • a) = c • ratFuncDerivFun F a := by
  set p₁ := a.num
  set q₁ := a.denom
  have ha : a = algebraMap F[X] F⟮X⟯ p₁ / algebraMap F[X] F⟮X⟯ q₁ :=
    (RatFunc.num_div_denom a).symm
  have hda : q₁ ≠ 0 := RatFunc.denom_ne_zero a
  have hdaK : algebraMap F[X] F⟮X⟯ q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hda
  have hca : c • a = algebraMap F[X] F⟮X⟯ (Polynomial.C c * p₁) /
      algebraMap F[X] F⟮X⟯ q₁ := by
    rw [ha, Algebra.smul_def, map_mul, mul_div_assoc,
      IsScalarTower.algebraMap_apply F F[X] F⟮X⟯, Polynomial.algebraMap_eq]
  rw [hca, ratFuncDerivFun_div F hda]
  rw [ha, ratFuncDerivFun_div F hda, Algebra.smul_def, Polynomial.derivative_C_mul]
  simp only [map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F F[X] F⟮X⟯]
  field_simp [hdaK]

private lemma ratFuncDerivFun_mul (a b : F⟮X⟯) :
    ratFuncDerivFun F (a * b) = a * ratFuncDerivFun F b + b * ratFuncDerivFun F a := by
  set p₁ := a.num
  set q₁ := a.denom
  set p₂ := b.num
  set q₂ := b.denom
  have ha : a = algebraMap F[X] F⟮X⟯ p₁ / algebraMap F[X] F⟮X⟯ q₁ :=
    (RatFunc.num_div_denom a).symm
  have hb : b = algebraMap F[X] F⟮X⟯ p₂ / algebraMap F[X] F⟮X⟯ q₂ :=
    (RatFunc.num_div_denom b).symm
  have hda : q₁ ≠ 0 := RatFunc.denom_ne_zero a
  have hdb : q₂ ≠ 0 := RatFunc.denom_ne_zero b
  have hdaK : algebraMap F[X] F⟮X⟯ q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hda
  have hdbK : algebraMap F[X] F⟮X⟯ q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hdb
  have hab : a * b = algebraMap F[X] F⟮X⟯ (p₁ * p₂) /
      algebraMap F[X] F⟮X⟯ (q₁ * q₂) := by
    rw [ha, hb, div_mul_div_comm, map_mul, map_mul]
  rw [hab, ratFuncDerivFun_div F (mul_ne_zero hda hdb), ha, hb,
    ratFuncDerivFun_div F hda, ratFuncDerivFun_div F hdb]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hdaK, hdbK]
  ring

/-- The canonical `F`-derivation `d/dX` on `F⟮X⟯`. -/
def ratFuncDeriv : Derivation F F⟮X⟯ F⟮X⟯ :=
  Derivation.mk'
    { toFun := ratFuncDerivFun F
      map_add' := ratFuncDerivFun_add F
      map_smul' := ratFuncDerivFun_smul F }
    (fun a b => ratFuncDerivFun_mul F a b)

@[simp]
lemma ratFuncDeriv_algebraMap (p : F[X]) :
    ratFuncDeriv F (algebraMap F[X] F⟮X⟯ p) =
      algebraMap F[X] F⟮X⟯ (Polynomial.derivative p) := by
  change ratFuncDerivFun F (algebraMap F[X] F⟮X⟯ p) = _
  have h1 : algebraMap F[X] F⟮X⟯ p = algebraMap F[X] F⟮X⟯ p / algebraMap F[X] F⟮X⟯ 1 := by
    simp
  rw [h1, ratFuncDerivFun_div F one_ne_zero]
  simp

@[simp]
lemma ratFuncDeriv_X : ratFuncDeriv F (RatFunc.X : F⟮X⟯) = 1 := by
  rw [← RatFunc.algebraMap_X, ratFuncDeriv_algebraMap]
  simp

end RatFuncDeriv

section FFDeriv

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Algebra F[X] L]
  [Algebra F⟮X⟯ L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L]

/-- Coefficient-wise application of `ratFuncDeriv F` to a polynomial over `F⟮X⟯`. -/
private def polyCoeffDeriv (Q : F⟮X⟯[X]) : F⟮X⟯[X] :=
  ∑ i ∈ Q.support, Polynomial.monomial i (ratFuncDeriv F (Q.coeff i))

private lemma polyCoeffDeriv_coeff (Q : F⟮X⟯[X]) (n : ℕ) :
    (polyCoeffDeriv (F := F) Q).coeff n = ratFuncDeriv F (Q.coeff n) := by
  simp only [polyCoeffDeriv, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n ∈ Q.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hn h
  · have h0 : Q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have : b ≠ n := fun heq => hn (heq ▸ hb)
    simp [this]

private lemma polyCoeffDeriv_add (P Q : F⟮X⟯[X]) :
    polyCoeffDeriv (F := F) (P + Q) =
      polyCoeffDeriv (F := F) P + polyCoeffDeriv (F := F) Q := by
  ext n; simp [polyCoeffDeriv_coeff]

private lemma polyCoeffDeriv_smul (c : F) (Q : F⟮X⟯[X]) :
    polyCoeffDeriv (F := F) (c • Q) = c • polyCoeffDeriv (F := F) Q := by
  ext n; simp [polyCoeffDeriv_coeff]

private lemma polyCoeffDeriv_mul (P Q : F⟮X⟯[X]) :
    polyCoeffDeriv (F := F) (P * Q) =
      polyCoeffDeriv (F := F) P * Q + P * polyCoeffDeriv (F := F) Q := by
  ext n
  simp only [polyCoeffDeriv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  ring

private lemma polyCoeffDeriv_C (h : F⟮X⟯) :
    polyCoeffDeriv (F := F) (Polynomial.C h) = Polynomial.C (ratFuncDeriv F h) := by
  ext n
  cases n with
  | zero => simp [polyCoeffDeriv_coeff]
  | succ k => simp [polyCoeffDeriv_coeff]

/-- Choosing a primitive element of `L / F⟮X⟯`. -/
private def primElem : L :=
  (Field.exists_primitive_element F⟮X⟯ L).choose

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] in
private lemma adjoin_primElem_eq_top :
    IntermediateField.adjoin F⟮X⟯ ({primElem (F := F) (L := L)} : Set L) = ⊤ :=
  (Field.exists_primitive_element F⟮X⟯ L).choose_spec

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] in
private lemma aeval_primElem_surjective :
    Function.Surjective (Polynomial.aeval (R := F⟮X⟯) (primElem (F := F) (L := L))) := by
  intro x
  have hmem : x ∈ (IntermediateField.adjoin F⟮X⟯
      ({primElem (F := F) (L := L)} : Set L)).toSubalgebra := by
    rw [adjoin_primElem_eq_top]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsIntegral.isIntegral (primElem (F := F) (L := L))).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  exact hmem

private def primElemDeriv : L :=
  -(Polynomial.aeval (primElem (F := F) (L := L))
      (polyCoeffDeriv (F := F) (minpoly F⟮X⟯ (primElem (F := F) (L := L))))) /
    Polynomial.aeval (primElem (F := F) (L := L))
      (Polynomial.derivative (minpoly F⟮X⟯ (primElem (F := F) (L := L))))

private def polyDerivEval (Q : F⟮X⟯[X]) : L :=
  Polynomial.aeval (primElem (F := F) (L := L)) (polyCoeffDeriv (F := F) Q) +
    Polynomial.aeval (primElem (F := F) (L := L)) (Polynomial.derivative Q) *
      primElemDeriv (F := F) (L := L)

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] in
private lemma polyDerivEval_add (P Q : F⟮X⟯[X]) :
    polyDerivEval (F := F) (L := L) (P + Q) =
      polyDerivEval (F := F) (L := L) P + polyDerivEval (F := F) (L := L) Q := by
  simp only [polyDerivEval, polyCoeffDeriv_add, map_add]
  ring

omit [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F[X] F⟮X⟯ L] in
private lemma polyDerivEval_smul (c : F) (Q : F⟮X⟯[X]) :
    polyDerivEval (F := F) (L := L) (c • Q) = c • polyDerivEval (F := F) (L := L) Q := by
  have h1 : ∀ R : F⟮X⟯[X], Polynomial.aeval (primElem (F := F) (L := L)) (c • R) =
      c • Polynomial.aeval (primElem (F := F) (L := L)) R := fun R => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply F F⟮X⟯ F⟮X⟯[X], Polynomial.algebraMap_eq,
      Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply F F⟮X⟯ L]
  simp only [polyDerivEval, polyCoeffDeriv_smul, Polynomial.derivative_smul, h1, smul_add,
    smul_mul_assoc]

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] in
private lemma polyDerivEval_mul (P Q : F⟮X⟯[X]) :
    polyDerivEval (F := F) (L := L) (P * Q) =
      Polynomial.aeval (primElem (F := F) (L := L)) P * polyDerivEval (F := F) (L := L) Q +
        Polynomial.aeval (primElem (F := F) (L := L)) Q * polyDerivEval (F := F) (L := L) P := by
  simp only [polyDerivEval, polyCoeffDeriv_mul, Polynomial.derivative_mul, map_add, map_mul]
  ring

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] in
private lemma polyDerivEval_minpoly :
    polyDerivEval (F := F) (L := L) (minpoly F⟮X⟯ (primElem (F := F) (L := L))) = 0 := by
  have hsep : (minpoly F⟮X⟯ (primElem (F := F) (L := L))).Separable :=
    Algebra.IsSeparable.isSeparable F⟮X⟯ (primElem (F := F) (L := L))
  have hne : Polynomial.aeval (primElem (F := F) (L := L))
      (Polynomial.derivative (minpoly F⟮X⟯ (primElem (F := F) (L := L)))) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval F⟮X⟯ (primElem (F := F) (L := L)))
  simp only [polyDerivEval, primElemDeriv]
  rw [mul_div_cancel₀ _ hne, add_neg_cancel]

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] in
private lemma polyDerivEval_eq_of_aeval_eq {P Q : F⟮X⟯[X]}
    (h : Polynomial.aeval (primElem (F := F) (L := L)) P =
      Polynomial.aeval (primElem (F := F) (L := L)) Q) :
    polyDerivEval (F := F) (L := L) P = polyDerivEval (F := F) (L := L) Q := by
  have hzero : Polynomial.aeval (primElem (F := F) (L := L)) (P - Q) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨R, hR⟩ := minpoly.dvd F⟮X⟯ (primElem (F := F) (L := L)) hzero
  have hsub : polyDerivEval (F := F) (L := L) (P - Q) = 0 := by
    rw [hR, polyDerivEval_mul, polyDerivEval_minpoly, minpoly.aeval, zero_mul, mul_zero, add_zero]
  have hsub' : polyDerivEval (F := F) (L := L) P - polyDerivEval (F := F) (L := L) Q = 0 := by
    have := polyDerivEval_add (F := F) (L := L) (P - Q) Q
    rw [sub_add_cancel, hsub, zero_add] at this
    rw [this, sub_self]
  exact sub_eq_zero.mp hsub'

private def ffDerivFun (x : L) : L :=
  polyDerivEval (F := F) (L := L) (aeval_primElem_surjective (F := F) (L := L) x).choose

omit [Algebra F L] [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] in
private lemma ffDerivFun_aeval (Q : F⟮X⟯[X]) :
    ffDerivFun (F := F) (L := L) (Polynomial.aeval (primElem (F := F) (L := L)) Q) =
      polyDerivEval (F := F) (L := L) Q :=
  polyDerivEval_eq_of_aeval_eq
    (aeval_primElem_surjective (F := F) (L := L) _).choose_spec

/-- The unique `F`-derivation on a finite separable function field `L / F(X)` extending `d/dX`. -/
def ffDeriv : Derivation F L L :=
  Derivation.mk'
    { toFun := ffDerivFun (F := F) (L := L)
      map_add' := fun x y => by
        obtain ⟨P, rfl⟩ := aeval_primElem_surjective (F := F) (L := L) x
        obtain ⟨Q, rfl⟩ := aeval_primElem_surjective (F := F) (L := L) y
        rw [← map_add, ffDerivFun_aeval, ffDerivFun_aeval, ffDerivFun_aeval, polyDerivEval_add]
      map_smul' := fun c x => by
        obtain ⟨P, rfl⟩ := aeval_primElem_surjective (F := F) (L := L) x
        have hsmul : c • Polynomial.aeval (primElem (F := F) (L := L)) P =
            Polynomial.aeval (primElem (F := F) (L := L)) (c • P) := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul,
            IsScalarTower.algebraMap_apply F F⟮X⟯ F⟮X⟯[X], Polynomial.algebraMap_eq,
            Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply F F⟮X⟯ L]
        rw [hsmul, ffDerivFun_aeval, ffDerivFun_aeval, polyDerivEval_smul]
        rfl }
    (fun x y => by
      obtain ⟨P, rfl⟩ := aeval_primElem_surjective (F := F) (L := L) x
      obtain ⟨Q, rfl⟩ := aeval_primElem_surjective (F := F) (L := L) y
      change ffDerivFun (F := F) (L := L) _ =
        _ * ffDerivFun (F := F) (L := L) _ + _ * ffDerivFun (F := F) (L := L) _
      rw [← map_mul, ffDerivFun_aeval, ffDerivFun_aeval, ffDerivFun_aeval, polyDerivEval_mul])

omit [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F[X] F⟮X⟯ L] in
@[simp]
lemma ffDeriv_algebraMap_ratFunc (h : F⟮X⟯) :
    ffDeriv (F := F) (L := L) (algebraMap F⟮X⟯ L h) =
      algebraMap F⟮X⟯ L (ratFuncDeriv F h) := by
  have hc : algebraMap F⟮X⟯ L h =
      Polynomial.aeval (primElem (F := F) (L := L)) (Polynomial.C h) := by simp
  change ffDerivFun (F := F) (L := L) (algebraMap F⟮X⟯ L h) = _
  rw [hc, ffDerivFun_aeval, polyDerivEval, polyCoeffDeriv_C]
  simp

omit [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F[X] F⟮X⟯ L] in
lemma ffDeriv_X :
    ffDeriv (F := F) (L := L) (algebraMap F⟮X⟯ L RatFunc.X) = 1 := by
  rw [ffDeriv_algebraMap_ratFunc, ratFuncDeriv_X, map_one]

omit [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F[X] F⟮X⟯ L] in
lemma ffDeriv_algebraMap_F (c : F) :
    ffDeriv (F := F) (L := L) (algebraMap F L c) = 0 :=
  Derivation.map_algebraMap _ c

/-- Transport of `ffDeriv` across `invFieldEquiv` to `InvField F L`. -/
def invDeriv : Derivation F (InvField F L) (InvField F L) :=
  Derivation.mk'
    { toFun := fun y => invFieldEquiv (F := F) (ffDeriv (F := F) (L := L) y.val)
      map_add' := fun x y => by
        change invFieldEquiv (F := F) (ffDeriv (F := F) (L := L) (x.val + y.val)) = _
        rw [map_add, map_add]
      map_smul' := fun c x => by
        have hsmul : (c • x).val = c • x.val := by
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        have hff : ffDeriv (F := F) (L := L) (c • x.val) =
            c • ffDeriv (F := F) (L := L) x.val :=
          map_smul (ffDeriv (F := F) (L := L)).toLinearMap c x.val
        change invFieldEquiv (F := F) (ffDeriv (F := F) (L := L) (c • x).val) = _
        rw [hsmul, hff]
        apply InvField.ext
        rw [invFieldEquiv_val, Algebra.smul_def, Algebra.smul_def]; rfl }
    (fun x y => by
      change invFieldEquiv (F := F) (ffDeriv (F := F) (L := L) (x.val * y.val)) = _
      rw [Derivation.leibniz]
      apply InvField.ext
      simp [smul_eq_mul]; rfl)

omit [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F[X] F⟮X⟯ L] in
@[simp]
lemma invDeriv_invFieldEquiv (x : L) :
    invDeriv (F := F) (L := L) (invFieldEquiv (F := F) x) =
      invFieldEquiv (F := F) (ffDeriv (F := F) (L := L) x) := by
  change invFieldEquiv (F := F)
    (ffDeriv (F := F) (L := L) (invFieldEquiv (F := F) x).val) = _
  rw [invFieldEquiv_val]

omit [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F[X] F⟮X⟯ L] in
lemma invDeriv_algebraMap_X :
    invDeriv (F := F) (L := L) (algebraMap F[X] (InvField F L) Polynomial.X) =
      -(algebraMap F[X] (InvField F L) Polynomial.X) ^ 2 := by
  have hX : algebraMap F[X] (InvField F L) Polynomial.X =
      invFieldEquiv (F := F) ((algebraMap F⟮X⟯ L RatFunc.X)⁻¹) := by
    rw [IsScalarTower.algebraMap_apply F[X] F⟮X⟯ (InvField F L), RatFunc.algebraMap_X]
    have h1 : (RatFunc.X : F⟮X⟯) = invEquiv F (RatFunc.X : F⟮X⟯)⁻¹ := by
      rw [map_inv₀, invEquiv_X, inv_inv]
    conv_lhs => rw [h1]
    rw [invFieldEquiv_algebraMap_ratFunc, map_inv₀]
  rw [hX, invDeriv_invFieldEquiv, Derivation.leibniz_inv, ffDeriv_X, smul_eq_mul, mul_one,
    map_neg, map_pow]

end FFDeriv

section LocalOrderAndMason

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra F[X] K]
  [Algebra F⟮X⟯ K] [IsScalarTower F F[X] K] [IsScalarTower F F⟮X⟯ K]
  [IsScalarTower F[X] F⟮X⟯ K] [FunctionField F K] [Algebra.IsSeparable F⟮X⟯ K]

omit [Algebra F K] [IsScalarTower F F[X] K] [IsScalarTower F F⟮X⟯ K] in
private lemma ordFin_zpow (v : HeightOneSpectrum (ringOfIntegers F K)) {f : K} (hf : f ≠ 0)
    (n : ℤ) : ordFin (F := F) v (f ^ n) = n * ordFin (F := F) v f := by
  cases n with
  | ofNat k => simp [ordFin_pow v hf k]
  | negSucc k =>
    rw [zpow_negSucc, ordFin_inv, ordFin_pow v hf (k + 1), Int.negSucc_eq]
    push_cast
    ring

omit [Algebra F⟮X⟯ K] [IsScalarTower F F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FunctionField F K] [Algebra.IsSeparable F⟮X⟯ K] in
private lemma deriv_algebraMap_poly_mem (D : Derivation F K K)
    (hX : D (algebraMap F[X] K Polynomial.X) ∈ Set.range (algebraMap (ringOfIntegers F K) K))
    (p : F[X]) :
    D (algebraMap F[X] K p) ∈ Set.range (algebraMap (ringOfIntegers F K) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb]⟩
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] K,
      Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    obtain ⟨a, ha⟩ := hX
    have hpow : D ((algebraMap F[X] K Polynomial.X) ^ n) ∈
        Set.range (algebraMap (ringOfIntegers F K) K) := by
      rw [Derivation.leibniz_pow]
      refine ⟨(n : ringOfIntegers F K) *
        (algebraMap F[X] (ringOfIntegers F K) Polynomial.X) ^ (n - 1) * a, ?_⟩
      rw [map_mul, map_mul, map_natCast, map_pow, ha,
        ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
      simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]
    obtain ⟨b, hb⟩ := hpow
    exact ⟨algebraMap F (ringOfIntegers F K) c * b, by
      rw [map_mul, hb, ← IsScalarTower.algebraMap_apply F (ringOfIntegers F K) K]⟩

omit [IsScalarTower F F⟮X⟯ K] in
private lemma exists_denom_mul_deriv_mem (D : Derivation F K K)
    (hX : D (algebraMap F[X] K Polynomial.X) ∈ Set.range (algebraMap (ringOfIntegers F K) K)) :
    ∃ c : ringOfIntegers F K, c ≠ 0 ∧
      ∀ r : ringOfIntegers F K,
        algebraMap (ringOfIntegers F K) K c * D (algebraMap (ringOfIntegers F K) K r) ∈
          Set.range (algebraMap (ringOfIntegers F K) K) := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := F[X]) (M := ringOfIntegers F K)
  have hclear : ∀ t : ringOfIntegers F K,
      ∃ d : ringOfIntegers F K, d ≠ 0 ∧
        algebraMap (ringOfIntegers F K) K d * D (algebraMap (ringOfIntegers F K) K t) ∈
          Set.range (algebraMap (ringOfIntegers F K) K) := by
    intro t
    obtain ⟨⟨a, d, hd⟩, had⟩ :=
      IsLocalization.surj (nonZeroDivisors (ringOfIntegers F K))
        (D (algebraMap (ringOfIntegers F K) K t))
    exact ⟨d, nonZeroDivisors.ne_zero hd, ⟨a, by rw [mul_comm, had]⟩⟩
  choose d hd0 hd_mem using hclear
  refine ⟨∏ t ∈ T, d t, Finset.prod_ne_zero_iff.mpr fun t _ => hd0 t, fun r => ?_⟩
  have hr : r ∈ Submodule.span F[X] (T : Set (ringOfIntegers F K)) := by rw [hT]; trivial
  obtain ⟨coeff, _, hcoeff⟩ := Submodule.mem_span_finset.mp hr
  rw [← hcoeff, map_sum, map_sum, Finset.mul_sum]
  have hsum_mem : ∀ (s : Finset (ringOfIntegers F K)) (f : ringOfIntegers F K → K),
      (∀ t ∈ s, f t ∈ Set.range (algebraMap (ringOfIntegers F K) K)) →
      (∑ t ∈ s, f t) ∈ Set.range (algebraMap (ringOfIntegers F K) K) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      obtain ⟨x, hx⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨y, hy⟩ := ih fun t ht => hf t (Finset.mem_insert_of_mem ht)
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
  refine hsum_mem _ _ fun t htT => ?_
  have hsmul : algebraMap (ringOfIntegers F K) K (coeff t • t) =
      algebraMap F[X] K (coeff t) * algebraMap (ringOfIntegers F K) K t := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K]
  rw [hsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
  obtain ⟨u, hu⟩ := deriv_algebraMap_poly_mem D hX (coeff t)
  obtain ⟨w, hw⟩ := hd_mem t
  have hprod_split : (∏ s ∈ T, d s) = d t * ∏ s ∈ T.erase t, d s :=
    (Finset.mul_prod_erase T d htT).symm
  refine ⟨algebraMap F[X] (ringOfIntegers F K) (coeff t) *
      (∏ s ∈ T.erase t, d s) * w + (∏ s ∈ T, d s) * t * u, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, map_mul, hw, hu,
    ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F K) K, hprod_split, map_mul]
  ring

omit [IsScalarTower F F[X] K] [IsScalarTower F F⟮X⟯ K] in
private lemma ordFin_deriv_ge_of_nonneg (D : Derivation F K K) {c : ringOfIntegers F K}
    (hc : ∀ r : ringOfIntegers F K,
      algebraMap (ringOfIntegers F K) K c * D (algebraMap (ringOfIntegers F K) K r) ∈
        Set.range (algebraMap (ringOfIntegers F K) K))
    (hc0 : c ≠ 0) (v : HeightOneSpectrum (ringOfIntegers F K)) {z : K}
    (hz : 0 ≤ ordFin (F := F) v z) (hDz : D z ≠ 0) :
    -ordFin (F := F) v (algebraMap (ringOfIntegers F K) K c) ≤ ordFin (F := F) v (D z) := by
  have hval : v.valuation K z ≤ 1 := (ordFin_nonneg_iff_valuation_le_one v z).mp hz
  obtain ⟨n, ⟨d, hd_mem⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer z hval
  have hd_not : d ∉ v.asIdeal := hd_mem
  have hd0 : d ≠ 0 := fun h => hd_not (h ▸ v.asIdeal.zero_mem)
  have hdK : algebraMap (ringOfIntegers F K) K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ringOfIntegers F K) K)).mpr hd0
  have hcK : algebraMap (ringOfIntegers F K) K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ringOfIntegers F K) K)).mpr hc0
  have hord_d : ordFin (F := F) v (algebraMap (ringOfIntegers F K) K d) = 0 := by
    have hge := ordFin_algebraMap_nonneg (F := F) v d
    by_contra hne
    have hpos : 0 < ordFin (F := F) v (algebraMap (ringOfIntegers F K) K d) := by omega
    exact hd_not ((ordFin_algebraMap_pos_iff v hd0).mp hpos)
  have hDeq : D z * algebraMap (ringOfIntegers F K) K d +
      z * D (algebraMap (ringOfIntegers F K) K d) =
      D (algebraMap (ringOfIntegers F K) K n) := by
    have := congrArg D hnd
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm] at this
    simpa only [mul_comm (algebraMap (ringOfIntegers F K) K d)] using this
  obtain ⟨an, han⟩ := hc n
  obtain ⟨ad, had⟩ := hc d
  have hcdDz : algebraMap (ringOfIntegers F K) K c *
      algebraMap (ringOfIntegers F K) K d * D z =
      algebraMap (ringOfIntegers F K) K an - z * algebraMap (ringOfIntegers F K) K ad := by
    linear_combination algebraMap (ringOfIntegers F K) K c * hDeq - han + z * had
  have hnonneg : 0 ≤ ordFin (F := F) v (algebraMap (ringOfIntegers F K) K c *
      algebraMap (ringOfIntegers F K) K d * D z) := by
    rw [hcdDz]
    by_cases h1 : algebraMap (ringOfIntegers F K) K an = 0
    · rw [h1, zero_sub, ordFin_neg]
      by_cases hz0 : z = 0
      · simp [hz0]
      · by_cases had0 : algebraMap (ringOfIntegers F K) K ad = 0
        · simp [had0]
        · rw [ordFin_mul v hz0 had0]
          have := ordFin_algebraMap_nonneg (F := F) v ad
          omega
    · by_cases h2 : z * algebraMap (ringOfIntegers F K) K ad = 0
      · rw [h2, sub_zero]; exact ordFin_algebraMap_nonneg (F := F) v an
      · have hne : algebraMap (ringOfIntegers F K) K an +
            -(z * algebraMap (ringOfIntegers F K) K ad) ≠ 0 := by
          rw [← sub_eq_add_neg, ← hcdDz]
          exact mul_ne_zero (mul_ne_zero hcK hdK) hDz
        have hmin := ordFin_add_ge_min v h1 (neg_ne_zero.mpr h2) hne
        rw [ordFin_neg] at hmin
        have hz0 : z ≠ 0 := left_ne_zero_of_mul h2
        have had0 : algebraMap (ringOfIntegers F K) K ad ≠ 0 := right_ne_zero_of_mul h2
        rw [ordFin_mul v hz0 had0] at hmin
        have han_ge := ordFin_algebraMap_nonneg (F := F) v an
        have had_ge := ordFin_algebraMap_nonneg (F := F) v ad
        rw [sub_eq_add_neg]
        omega
  rw [ordFin_mul v (mul_ne_zero hcK hdK) hDz, ordFin_mul v hcK hdK, hord_d, add_zero] at hnonneg
  omega

omit [IsScalarTower F F[X] K] [IsScalarTower F F⟮X⟯ K] in
private lemma ordFin_deriv_ge (D : Derivation F K K) {c : ringOfIntegers F K}
    (hc : ∀ r : ringOfIntegers F K,
      algebraMap (ringOfIntegers F K) K c * D (algebraMap (ringOfIntegers F K) K r) ∈
        Set.range (algebraMap (ringOfIntegers F K) K))
    (hc0 : c ≠ 0) (v : HeightOneSpectrum (ringOfIntegers F K)) {z : K}
    (hz : z ≠ 0) (hDz : D z ≠ 0) :
    ordFin (F := F) v z - 1 - ordFin (F := F) v (algebraMap (ringOfIntegers F K) K c) ≤
      ordFin (F := F) v (D z) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer' K
  set πK : K := algebraMap (ringOfIntegers F K) K π
  have hπK : πK ≠ 0 := by
    intro h0
    have : v.valuation K πK = 0 := by rw [h0, map_zero]
    rw [hπ] at this
    exact WithZero.coe_ne_zero this
  have hord_π : ordFin (F := F) v πK = 1 := by
    change @ite _ (πK = 0) (Classical.propDecidable _) 0 (-WithZero.log (v.valuation K πK)) = 1
    split_ifs with h0
    · exact absurd h0 hπK
    · rw [hπ, WithZero.log_exp, neg_neg]
  set k : ℤ := ordFin (F := F) v z
  set u : K := z * πK ^ (-k)
  have hu0 : u ≠ 0 := mul_ne_zero hz (zpow_ne_zero (-k) hπK)
  have hord_u : ordFin (F := F) v u = 0 := by
    rw [ordFin_mul v hz (zpow_ne_zero (-k) hπK), ordFin_zpow v hπK (-k), hord_π]
    omega
  have hz_eq : z = u * πK ^ k := by
    rw [mul_assoc, ← zpow_add₀ hπK, neg_add_cancel, zpow_zero, mul_one]
  have hDz_eq : D z = D u * πK ^ k + u * ((k : K) * πK ^ (k - 1) * D πK) := by
    conv_lhs => rw [hz_eq]
    rw [Derivation.leibniz, Derivation.leibniz_zpow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      zsmul_eq_mul, mul_comm (πK ^ k)]
    ring
  have hterm1 : D u * πK ^ k ≠ 0 →
      k - 1 - ordFin (F := F) v (algebraMap (ringOfIntegers F K) K c) ≤
        ordFin (F := F) v (D u * πK ^ k) := by
    intro hne
    have hDu : D u ≠ 0 := left_ne_zero_of_mul hne
    have hb := ordFin_deriv_ge_of_nonneg D hc hc0 v (le_of_eq hord_u.symm) hDu
    rw [ordFin_mul v hDu (zpow_ne_zero k hπK), ordFin_zpow v hπK k, hord_π]
    omega
  have hterm2 : u * ((k : K) * πK ^ (k - 1) * D πK) ≠ 0 →
      k - 1 - ordFin (F := F) v (algebraMap (ringOfIntegers F K) K c) ≤
        ordFin (F := F) v (u * ((k : K) * πK ^ (k - 1) * D πK)) := by
    intro hne
    have hrest : (k : K) * πK ^ (k - 1) * D πK ≠ 0 := right_ne_zero_of_mul hne
    have hkπ : (k : K) * πK ^ (k - 1) ≠ 0 := left_ne_zero_of_mul hrest
    have hk0 : (k : K) ≠ 0 := left_ne_zero_of_mul hkπ
    have hDπ : D πK ≠ 0 := right_ne_zero_of_mul hrest
    have hDπ_ge := ordFin_deriv_ge_of_nonneg D hc hc0 v (by rw [hord_π]; norm_num) hDπ
    have hk_ge : 0 ≤ ordFin (F := F) v (k : K) := by
      have hk_map : (k : K) = algebraMap (ringOfIntegers F K) K (k : ringOfIntegers F K) := by
        simp
      rw [hk_map]
      exact ordFin_algebraMap_nonneg v _
    rw [ordFin_mul v hu0 hrest, ordFin_mul v hkπ hDπ, ordFin_mul v hk0 (zpow_ne_zero _ hπK),
      ordFin_zpow v hπK (k - 1), hord_u, hord_π]
    omega
  rw [hDz_eq] at hDz ⊢
  by_cases h1 : D u * πK ^ k = 0
  · rw [h1, zero_add] at hDz ⊢
    exact hterm2 hDz
  · by_cases h2 : u * ((k : K) * πK ^ (k - 1) * D πK) = 0
    · rw [h2, add_zero] at hDz ⊢
      exact hterm1 hDz
    · exact le_trans (le_min (hterm1 h1) (hterm2 h2)) (ordFin_add_ge_min v h1 h2 hDz)

end LocalOrderAndMason

section MasonStothers

variable {F L : Type*} [Field F] [IsAlgClosed F] [Field L] [Algebra F L] [Algebra F[X] L]
  [Algebra F⟮X⟯ L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L]

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
/-- Predicate stating that `z : L` is an `S`-unit (nonzero with zero order outside `S`). -/
@[expose] def IsSUnit (S : Finset (HeightOneSpectrum (ringOfIntegers F L))) (z : L) : Prop :=
  z ≠ 0 ∧ ∀ v : HeightOneSpectrum (ringOfIntegers F L), v ∉ S → ordFin (F := F) v z = 0

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
@[simp]
lemma isSUnit_one (S : Finset (HeightOneSpectrum (ringOfIntegers F L))) :
    IsSUnit (F := F) S (1 : L) :=
  ⟨one_ne_zero, fun v _ => ordFin_one v⟩

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
lemma isSUnit_mul {S : Finset (HeightOneSpectrum (ringOfIntegers F L))} {x y : L}
    (hx : IsSUnit (F := F) S x) (hy : IsSUnit (F := F) S y) :
    IsSUnit (F := F) S (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun v hv => by
    rw [ordFin_mul v hx.1 hy.1, hx.2 v hv, hy.2 v hv, add_zero]⟩

omit [IsAlgClosed F] [Algebra F L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L] in
lemma isSUnit_of_pow {S : Finset (HeightOneSpectrum (ringOfIntegers F L))} {x : L} {k : ℕ}
    (hk : k ≠ 0) (hxk : IsSUnit (F := F) S (x ^ k)) :
    IsSUnit (F := F) S x := by
  have hx0 : x ≠ 0 := fun h0 => hxk.1 (by rw [h0, zero_pow hk])
  refine ⟨hx0, fun v hv => ?_⟩
  have h0 := hxk.2 v hv
  rw [ordFin_pow v hx0 k] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hk)

/-- **Mason–Stothers height bound** for separable function fields `L / F(X)` over an algebraically
closed constant field `F`: there is a constant `C` depending only on `L` such that every `z : L`
with `ffDeriv z ≠ 0` for which `z` and `1 - z` are `S`-units satisfies
`ffHeight z ≤ S.card + infPlaces.card + C`. -/
theorem exists_mason_stothers_bound :
    ∃ C : ℕ, ∀ (S : Finset (HeightOneSpectrum (ringOfIntegers F L))) (z : L),
      ffDeriv (F := F) (L := L) z ≠ 0 →
      IsSUnit (F := F) S z → IsSUnit (F := F) S (1 - z) →
      ffHeight (F := F) z ≤ S.card + (infPlaces (F := F) (L := L)).card + C := by
  classical
  have hX1 : ffDeriv (F := F) (L := L) (algebraMap F[X] L Polynomial.X) ∈
      Set.range (algebraMap (ringOfIntegers F L) L) := by
    refine ⟨1, ?_⟩
    rw [map_one, IsScalarTower.algebraMap_apply F[X] F⟮X⟯ L, RatFunc.algebraMap_X, ffDeriv_X]
  have hX2 : invDeriv (F := F) (L := L) (algebraMap F[X] (InvField F L) Polynomial.X) ∈
      Set.range (algebraMap (ringOfIntegers F (InvField F L)) (InvField F L)) := by
    refine ⟨-(algebraMap F[X] (ringOfIntegers F (InvField F L)) Polynomial.X) ^ 2, ?_⟩
    rw [invDeriv_algebraMap_X, map_neg, map_pow,
      ← IsScalarTower.algebraMap_apply F[X] (ringOfIntegers F (InvField F L)) (InvField F L)]
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_denom_mul_deriv_mem (ffDeriv (F := F) (L := L)) hX1
  obtain ⟨c₂, hc₂0, hc₂⟩ := exists_denom_mul_deriv_mem (invDeriv (F := F) (L := L)) hX2
  set C₁ : ℤ := ∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
    ordFin (F := F) v (algebraMap (ringOfIntegers F L) L c₁)
  set C₂ : ℤ := ∑ w ∈ infPlaces (F := F) (L := L),
    ordFin (F := F) (L := InvField F L) w (algebraMap (ringOfIntegers F (InvField F L)) _ c₂)
  have hC₁_nn : 0 ≤ C₁ := finsum_nonneg fun v => ordFin_algebraMap_nonneg v c₁
  have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun w _ => ordFin_algebraMap_nonneg w c₂
  refine ⟨(C₁ + C₂).toNat, fun S z hDz hz h1z => ?_⟩
  set f : L := ffDeriv (F := F) (L := L) z / z
  have hf0 : f ≠ 0 := div_ne_zero hDz hz.1
  have hD1z : ffDeriv (F := F) (L := L) (1 - z) = -ffDeriv (F := F) (L := L) z := by
    rw [Derivation.map_sub, Derivation.map_one_eq_zero, zero_sub]
  have hD1z0 : ffDeriv (F := F) (L := L) (1 - z) ≠ 0 := by rw [hD1z]; exact neg_ne_zero.mpr hDz
  have hfin_out : ∀ v : HeightOneSpectrum (ringOfIntegers F L), v ∉ S →
      max (0 : ℤ) (ordFin (F := F) v (1 - z)) -
        ordFin (F := F) v (algebraMap (ringOfIntegers F L) L c₁) ≤
        ordFin (F := F) v f := by
    intro v hv
    rw [h1z.2 v hv, max_self, zero_sub, ordFin_div v hDz hz.1, hz.2 v hv, sub_zero]
    exact ordFin_deriv_ge_of_nonneg (ffDeriv (F := F) (L := L)) hc₁ hc₁0 v
      (le_of_eq (hz.2 v hv).symm) hDz
  have hfin_in : ∀ v : HeightOneSpectrum (ringOfIntegers F L),
      max (0 : ℤ) (ordFin (F := F) v (1 - z)) - 1 -
        ordFin (F := F) v (algebraMap (ringOfIntegers F L) L c₁) ≤
        ordFin (F := F) v f := by
    intro v
    by_cases hpos : 0 < ordFin (F := F) v (1 - z)
    · have hz_ord : ordFin (F := F) v z = 0 := by
        have hlt : ordFin (F := F) v (1 : L) < ordFin (F := F) v (-(1 - z)) := by
          rw [ordFin_one, ordFin_neg]; exact hpos
        have heq : (1 : L) + -(1 - z) = z := by ring
        rw [← heq, ordFin_add_eq_left_of_lt v one_ne_zero (neg_ne_zero.mpr h1z.1) hlt, ordFin_one]
      have hb := ordFin_deriv_ge (ffDeriv (F := F) (L := L)) hc₁ hc₁0 v h1z.1 hD1z0
      rw [hD1z, ordFin_neg] at hb
      rw [ordFin_div v hDz hz.1, hz_ord, sub_zero, max_eq_right (le_of_lt hpos)]
      exact hb
    · have hb := ordFin_deriv_ge (ffDeriv (F := F) (L := L)) hc₁ hc₁0 v hz.1 hDz
      rw [ordFin_div v hDz hz.1, max_eq_left (not_lt.mp hpos)]
      omega
  have hinf_in : ∀ w ∈ infPlaces (F := F) (L := L),
      max (0 : ℤ) (ordInf (F := F) (L := L) w (1 - z)) - 1 -
        ordFin (F := F) (L := InvField F L) w
          (algebraMap (ringOfIntegers F (InvField F L)) _ c₂) ≤
        ordInf (F := F) (L := L) w f := by
    intro w _
    set ez : InvField F L := invFieldEquiv (F := F) z
    have hez0 : ez ≠ 0 := (map_ne_zero_iff _ invFieldEquiv.injective).mpr hz.1
    have he1z0 : (1 : InvField F L) - ez ≠ 0 := by
      have : (1 : InvField F L) - ez = invFieldEquiv (F := F) (1 - z) := by
        rw [map_sub, map_one]
      rw [this]
      exact (map_ne_zero_iff _ invFieldEquiv.injective).mpr h1z.1
    have hDez0 : invDeriv (F := F) (L := L) ez ≠ 0 := by
      rw [invDeriv_invFieldEquiv]
      exact (map_ne_zero_iff _ invFieldEquiv.injective).mpr hDz
    have hDe1z : invDeriv (F := F) (L := L) (1 - ez) = -invDeriv (F := F) (L := L) ez := by
      rw [Derivation.map_sub, Derivation.map_one_eq_zero, zero_sub]
    have hDe1z0 : invDeriv (F := F) (L := L) (1 - ez) ≠ 0 := by
      rw [hDe1z]; exact neg_ne_zero.mpr hDez0
    have hord_f : ordInf (F := F) (L := L) w f =
        ordFin (F := F) (L := InvField F L) w (invDeriv (F := F) (L := L) ez) -
          ordFin (F := F) (L := InvField F L) w ez := by
      change ordFin (F := F) (L := InvField F L) w (invFieldEquiv (F := F) f) = _
      rw [map_div₀, ← invDeriv_invFieldEquiv, ordFin_div w hDez0 hez0]
    have hord_1z : ordInf (F := F) (L := L) w (1 - z) =
        ordFin (F := F) (L := InvField F L) w (1 - ez) := by
      change ordFin (F := F) (L := InvField F L) w (invFieldEquiv (F := F) (1 - z)) = _
      rw [map_sub, map_one]
    rw [hord_f, hord_1z]
    by_cases hpos : 0 < ordFin (F := F) (L := InvField F L) w (1 - ez)
    · have hz_ord : ordFin (F := F) (L := InvField F L) w ez = 0 := by
        have hlt : ordFin (F := F) (L := InvField F L) w 1 <
            ordFin (F := F) (L := InvField F L) w (-(1 - ez)) := by
          rw [ordFin_one, ordFin_neg]; exact hpos
        have heq : (1 : InvField F L) + -(1 - ez) = ez := by ring
        rw [← heq, ordFin_add_eq_left_of_lt w one_ne_zero (neg_ne_zero.mpr he1z0) hlt, ordFin_one]
      have hb := ordFin_deriv_ge (invDeriv (F := F) (L := L)) hc₂ hc₂0 w he1z0 hDe1z0
      rw [hDe1z, ordFin_neg] at hb
      rw [hz_ord, sub_zero, max_eq_right (le_of_lt hpos)]
      exact hb
    · have hb := ordFin_deriv_ge (invDeriv (F := F) (L := L)) hc₂ hc₂0 w hez0 hDez0
      rw [max_eq_left (not_lt.mp hpos)]
      omega
  have hsupp_f := finite_support_ordFin (F := F) f
  have hsupp_1z := finite_support_ordFin (F := F) (1 - z)
  have hsupp_c1 := finite_support_ordFin (F := F) (algebraMap (ringOfIntegers F L) L c₁)
  set U : Finset (HeightOneSpectrum (ringOfIntegers F L)) :=
    S ∪ hsupp_f.toFinset ∪ hsupp_1z.toFinset ∪ hsupp_c1.toFinset
  have hS_sub : S ⊆ U := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hsum_f : (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L), ordFin (F := F) v f) =
      ∑ v ∈ U, ordFin (F := F) v f :=
    finsum_eq_sum_of_support_subset _ fun v hv =>
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (hsupp_f.mem_toFinset.mpr hv)))
  have hsum_1z : (∑ᶠ v : HeightOneSpectrum (ringOfIntegers F L),
        max (0 : ℤ) (ordFin (F := F) v (1 - z))) =
      ∑ v ∈ U, max (0 : ℤ) (ordFin (F := F) v (1 - z)) :=
    finsum_eq_sum_of_support_subset _ fun v hv => by
      have hne : ordFin (F := F) v (1 - z) ≠ 0 := fun h0 => hv (by simp [h0])
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsupp_1z.mem_toFinset.mpr hne))
  have hsum_c1 : C₁ = ∑ v ∈ U, ordFin (F := F) v (algebraMap (ringOfIntegers F L) L c₁) :=
    finsum_eq_sum_of_support_subset _ fun v hv =>
      Finset.mem_union_right _ (hsupp_c1.mem_toFinset.mpr hv)
  have hfin_ineq :
      (∑ v ∈ U, max (0 : ℤ) (ordFin (F := F) v (1 - z))) - (S.card : ℤ) - C₁ ≤
        ∑ v ∈ U, ordFin (F := F) v f := by
    rw [hsum_c1]
    have hcard : (S.card : ℤ) = ∑ v ∈ U, if v ∈ S then (1 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
    rw [hcard, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ S
    · simp only [hv, ite_true]; exact hfin_in v
    · simp only [hv, ite_false, sub_zero]; exact hfin_out v hv
  have hinf_ineq :
      (∑ w ∈ infPlaces (F := F) (L := L), max (0 : ℤ) (ordInf (F := F) (L := L) w (1 - z))) -
        ((infPlaces (F := F) (L := L)).card : ℤ) - C₂ ≤
        ∑ w ∈ infPlaces (F := F) (L := L), ordInf (F := F) (L := L) w f := by
    have hcard : ((infPlaces (F := F) (L := L)).card : ℤ) =
        ∑ _w ∈ infPlaces (F := F) (L := L), (1 : ℤ) := by
      simp
    rw [hcard, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hinf_in
  have hpf := sum_ordFin_add_sum_ordInf_eq_zero (F := F) hf0
  have hht := ffHeight_eq_sum_pos (F := F) (1 - z)
  rw [ffHeight_one_sub] at hht
  zify
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ C₁ + C₂)]
  omega

end MasonStothers

section DerivKernel

variable {F L : Type*} [Field F] [IsAlgClosed F] [Field L] [Algebra F L] [Algebra F[X] L]
  [Algebra F⟮X⟯ L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L]

/-- The kernel of `ffDeriv` as a subfield of `L`. -/
private def kerDerivSubfield : Subfield L where
  carrier := {x : L | ffDeriv (F := F) (L := L) x = 0}
  zero_mem' := map_zero _
  one_mem' := Derivation.map_one_eq_zero _
  add_mem' hx hy := by
    change ffDeriv (F := F) (L := L) (_ + _) = 0
    rw [map_add, hx, hy, add_zero]
  neg_mem' hx := by
    change ffDeriv (F := F) (L := L) (-_) = 0
    rw [map_neg, hx, neg_zero]
  mul_mem' hx hy := by
    change ffDeriv (F := F) (L := L) (_ * _) = 0
    rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  inv_mem' x hx := by
    change ffDeriv (F := F) (L := L) x⁻¹ = 0
    rw [Derivation.leibniz_inv, hx, smul_zero]

/-- The kernel of `ffDeriv` as an `F`-intermediate field of `L`. -/
private def kerDerivField : IntermediateField F L :=
  (kerDerivSubfield (F := F) (L := L)).toIntermediateField fun c => ffDeriv_algebraMap_F c

omit [Algebra F[X] L] [Algebra F⟮X⟯ L] [IsScalarTower F F[X] L] [IsScalarTower F F⟮X⟯ L]
  [IsScalarTower F[X] F⟮X⟯ L] [FunctionField F L] [Algebra.IsSeparable F⟮X⟯ L] in
/-- Any element of `L` outside the constant field `F` is transcendental over `F` (when `F` is
algebraically closed). -/
private lemma transcendental_of_notMem_range {z : L}
    (hz : z ∉ Set.range (algebraMap F L)) : Transcendental F z := by
  intro halg
  have hint : IsIntegral F z := halg.isIntegral
  have hirr : Irreducible (minpoly F z) := minpoly.irreducible hint
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly F z)
    (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hc
  have hu_unit : IsUnit u :=
    (hirr.isUnit_or_isUnit hu).resolve_left (Polynomial.prime_X_sub_C c).not_isUnit
  obtain ⟨a, ha0, rfl⟩ := Polynomial.isUnit_iff.mp hu_unit
  have h0 := minpoly.aeval F z
  rw [hu, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
    mul_eq_zero] at h0
  have haL : algebraMap F L a ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr ha0.ne_zero
  exact hz ⟨c, (sub_eq_zero.mp (h0.resolve_right haL)).symm⟩

/-- In characteristic `0`, the kernel of `ffDeriv` is exactly the constant field `F`. -/
theorem ffDeriv_eq_zero_iff_charZero [CharZero F] {z : L} :
    ffDeriv (F := F) (L := L) z = 0 ↔ z ∈ Set.range (algebraMap F L) := by
  classical
  constructor
  · intro hDz
    by_contra hz
    have htrans : Transcendental F z := transcendental_of_notMem_range hz
    have halg_z : IsAlgebraic F⟮X⟯ z := (Algebra.IsIntegral.isIntegral z).isAlgebraic
    obtain ⟨P, hP0, hPz⟩ := halg_z
    let q : ℕ → F[X] := fun i =>
      if _ : i ∈ P.support then
        (P.coeff i).num * ∏ j ∈ P.support.erase i, (P.coeff j).denom
      else 0
    set D : F[X] := ∏ j ∈ P.support, (P.coeff j).denom
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _
    have hq_eq : ∀ i ∈ P.support,
        algebraMap F[X] F⟮X⟯ (q i) = algebraMap F[X] F⟮X⟯ D * P.coeff i := by
      intro i hi
      simp only [q, hi, ↓reduceDIte, map_mul]
      set rn := (P.coeff i).num
      set rd := (P.coeff i).denom
      have hnd : algebraMap F[X] F⟮X⟯ rn / algebraMap F[X] F⟮X⟯ rd = P.coeff i :=
        RatFunc.num_div_denom (P.coeff i)
      have hsplit : D = rd * ∏ j ∈ P.support.erase i, (P.coeff j).denom :=
        (Finset.mul_prod_erase P.support (fun j => (P.coeff j).denom) hi).symm
      have hd0 : algebraMap F[X] F⟮X⟯ rd ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr (RatFunc.denom_ne_zero _)
      rw [hsplit, map_mul, mul_comm (algebraMap F[X] F⟮X⟯ rd), mul_assoc, ← hnd,
        mul_div_cancel₀ _ hd0, mul_comm]
    have hsum_q : ∑ i ∈ P.support, algebraMap F[X] L (q i) * z ^ i = 0 := by
      have h1 : ∑ i ∈ P.support, algebraMap F[X] L (q i) * z ^ i =
          algebraMap F[X] L D * Polynomial.aeval z P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [IsScalarTower.algebraMap_apply F[X] F⟮X⟯ L, hq_eq i hi, map_mul,
          ← IsScalarTower.algebraMap_apply F[X] F⟮X⟯ L, mul_assoc]
      rw [h1, hPz, mul_zero]
    set M : ℕ := P.support.sup (fun i => (q i).natDegree) + 1
    let c : ℕ → kerDerivField (F := F) (L := L) := fun j =>
      ∑ i ∈ P.support, algebraMap F (kerDerivField (F := F) (L := L)) ((q i).coeff j) *
        (⟨z, hDz⟩ : kerDerivField (F := F) (L := L)) ^ i
    set R : (kerDerivField (F := F) (L := L))[X] :=
      ∑ j ∈ Finset.range M, Polynomial.monomial j (c j)
    have hR0 : R ≠ 0 := by
      have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
      obtain ⟨i₀, hi₀⟩ := hsupp
      have hqi₀ : q i₀ ≠ 0 := by
        intro h0
        have h1 := hq_eq i₀ hi₀
        rw [h0, map_zero] at h1
        have hDK : algebraMap F[X] F⟮X⟯ D ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hD0
        exact (Polynomial.mem_support_iff.mp hi₀) ((mul_eq_zero.mp h1.symm).resolve_left hDK)
      obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hqi₀
      have hj₀M : j₀ < M :=
        Nat.lt_succ_of_le (le_trans (Polynomial.le_natDegree_of_mem_supp j₀ hj₀)
          (Finset.le_sup (f := fun i => (q i).natDegree) hi₀))
      intro hR
      have hcoeff0 : R.coeff j₀ = 0 := by rw [hR, Polynomial.coeff_zero]
      have hcoeff_eq : R.coeff j₀ = c j₀ := by
        simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_range.mpr hj₀M) h
      rw [hcoeff_eq] at hcoeff0
      set S : F[X] := ∑ i ∈ P.support, Polynomial.monomial i ((q i).coeff j₀)
      have hS0 : S ≠ 0 := by
        intro hS
        have hSi0 : S.coeff i₀ = 0 := by rw [hS, Polynomial.coeff_zero]
        have : S.coeff i₀ = (q i₀).coeff j₀ := by
          simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd hi₀ h
        rw [this] at hSi0
        exact Polynomial.mem_support_iff.mp hj₀ hSi0
      have haeval_S : Polynomial.aeval z S = 0 := by
        have hval := congrArg (algebraMap (kerDerivField (F := F) (L := L)) L) hcoeff0
        simp only [c, map_zero, map_sum, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply F (kerDerivField (F := F) (L := L)) L] at hval
        simp only [S, map_sum, Polynomial.aeval_monomial]
        exact hval
      exact htrans ⟨S, hS0, haeval_S⟩
    have hRX : Polynomial.aeval (algebraMap F⟮X⟯ L RatFunc.X) R = 0 := by
      simp only [R, map_sum, Polynomial.aeval_monomial]
      have hstep : ∀ j ∈ Finset.range M,
          (algebraMap (kerDerivField (F := F) (L := L)) L (c j)) *
            (algebraMap F⟮X⟯ L RatFunc.X) ^ j =
          ∑ i ∈ P.support, (algebraMap F L ((q i).coeff j) * (algebraMap F⟮X⟯ L RatFunc.X) ^ j) *
            z ^ i := by
        intro j _
        have hcj : algebraMap (kerDerivField (F := F) (L := L)) L (c j) =
            ∑ i ∈ P.support, algebraMap F L ((q i).coeff j) * z ^ i := by
          simp only [c, map_sum, map_mul, map_pow,
            ← IsScalarTower.algebraMap_apply F (kerDerivField (F := F) (L := L)) L]
          rfl
        rw [hcj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      have hinner : ∀ i ∈ P.support,
          (∑ j ∈ Finset.range M,
              algebraMap F L ((q i).coeff j) * (algebraMap F⟮X⟯ L RatFunc.X) ^ j * z ^ i) =
            algebraMap F[X] L (q i) * z ^ i := by
        intro i hi
        rw [← Finset.sum_mul]
        congr 1
        have hdeg : (q i).natDegree < M :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (q k).natDegree) hi)
        conv_rhs => rw [Polynomial.as_sum_range' (q i) M hdeg, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply F F[X] L,
          IsScalarTower.algebraMap_apply F[X] F⟮X⟯ L, RatFunc.algebraMap_X]
      rw [Finset.sum_congr rfl hinner]
      exact hsum_q
    have hint_X : IsIntegral (kerDerivField (F := F) (L := L)) (algebraMap F⟮X⟯ L RatFunc.X) :=
      IsAlgebraic.isIntegral ⟨R, hR0, hRX⟩
    let Dker : Derivation (kerDerivField (F := F) (L := L)) L L :=
      Derivation.mk'
        { toFun := ffDeriv (F := F) (L := L)
          map_add' := map_add _
          map_smul' := fun k x => by
            change ffDeriv (F := F) (L := L) (k.1 * x) = k.1 * ffDeriv (F := F) (L := L) x
            rw [Derivation.leibniz, show ffDeriv (F := F) (L := L) k.1 = 0 from k.2,
              smul_zero, add_zero, smul_eq_mul] }
        (fun x y => Derivation.leibniz _ x y)
    set g := minpoly (kerDerivField (F := F) (L := L)) (algebraMap F⟮X⟯ L RatFunc.X)
    have hg_der0 :
        Polynomial.aeval (algebraMap F⟮X⟯ L RatFunc.X) (Polynomial.derivative g) = 0 := by
      have h1 := Dker.map_aeval g (algebraMap F⟮X⟯ L RatFunc.X)
      rw [minpoly.aeval, map_zero] at h1
      have hDX : Dker (algebraMap F⟮X⟯ L RatFunc.X) = 1 := ffDeriv_X
      rw [hDX, smul_eq_mul, mul_one] at h1
      exact h1.symm
    have hcz : CharZero (kerDerivField (F := F) (L := L)) :=
      charZero_of_injective_algebraMap (algebraMap F (kerDerivField (F := F) (L := L))).injective
    have hg_pos : 0 < g.natDegree := minpoly.natDegree_pos hint_X
    have hg_der_ne : Polynomial.derivative g ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : (kerDerivField (F := F) (L := L))[X] =>
        p.coeff (g.natDegree - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hg_pos] at hc
      have hlc : g.coeff g.natDegree = 1 := (minpoly.monic hint_X).leadingCoeff
      rw [hlc, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hg_pos] at hc
      exact (Nat.cast_ne_zero.mpr hg_pos.ne') hc
    have hdvd : g ∣ Polynomial.derivative g :=
      minpoly.dvd (kerDerivField (F := F) (L := L)) (algebraMap F⟮X⟯ L RatFunc.X) hg_der0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hg_der_ne
    have hlt := Polynomial.natDegree_derivative_lt hg_pos.ne'
    omega
  · rintro ⟨c, rfl⟩
    exact ffDeriv_algebraMap_F c

private lemma mem_subfield_of_finrank_eq_one {K : Type*} [Field K] (S : Subfield K)
    (h1 : Module.finrank S K = 1) (x : K) : x ∈ S := by
  have _ : Module.Finite S K := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 1) S K := Module.finBasisOfFinrankEq S K h1
  have hrep1 : (b.repr 1 0 : S) • b 0 = (1 : K) := by
    have := b.sum_repr 1
    simpa only [Fin.sum_univ_one] using this
  have hrepx : (b.repr x 0 : S) • b 0 = x := by
    have := b.sum_repr x
    simpa only [Fin.sum_univ_one] using this
  have hc0 : b.repr 1 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hrep1
    exact zero_ne_one hrep1
  have hb0 : b 0 = ((b.repr 1 0)⁻¹ : S) • (1 : K) :=
    calc
      b 0 = (1 : S) • b 0 := (one_smul _ _).symm
      _ = ((b.repr 1 0)⁻¹ * b.repr 1 0) • b 0 := by rw [inv_mul_cancel₀ hc0]
      _ = ((b.repr 1 0)⁻¹ : S) • ((b.repr 1 0 : S) • b 0) := mul_smul _ _ _
      _ = ((b.repr 1 0)⁻¹ : S) • (1 : K) := by rw [hrep1]
  rw [← hrepx, hb0, smul_smul]
  change ((b.repr x 0 * (b.repr 1 0)⁻¹ : S) : K) * 1 ∈ S
  rw [mul_one]
  exact (b.repr x 0 * (b.repr 1 0)⁻¹).2

omit [IsAlgClosed F] in
private lemma poly_pow_prime_coeff {p : ℕ} [Fact p.Prime] [CharP F p] (q : F[X]) (n : ℕ) :
    (q ^ p).coeff n = if p ∣ n then (q.coeff (n / p)) ^ p else 0 := by
  have _ : ExpChar F[X] p := ExpChar.prime Fact.out
  have hpow : q ^ p = ∑ k ∈ q.support, Polynomial.C ((q.coeff k) ^ p) * Polynomial.X ^ (p * k) := by
    conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm k p]
  rw [hpow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [Nat.mul_div_cancel_left m (Fact.out : p.Prime).pos]
    by_cases hm : m ∈ q.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        have : ¬ (p * m = p * k) := fun h =>
          hkm (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h).symm
        simp [this]
      · intro h; exact absurd hm h
    · have h0 : q.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      rw [h0, zero_pow hp0]
      refine Finset.sum_eq_zero fun k hk => ?_
      have : ¬ (p * m = p * k) := fun h =>
        hm ((Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h) ▸ hk)
      simp [this]
  · simp only [hdvd, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬ (n = p * k) := fun h => hdvd ⟨k, h⟩
    simp [this]

omit [Algebra F[X] L] [IsScalarTower F F[X] L] [IsScalarTower F[X] F⟮X⟯ L] in
/-- In characteristic `p > 0`, the kernel of `ffDeriv` is exactly the subfield `L^p` of `p`-th
powers. -/
theorem ffDeriv_eq_zero_iff_charP (p : ℕ) [Fact p.Prime] [CharP F p] {z : L} :
    ffDeriv (F := F) (L := L) z = 0 ↔ z ∈ Set.range (fun x : L => x ^ p) := by
  classical
  have hp : p.Prime := Fact.out
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have _ : ExpChar L p := ExpChar.prime hp
  have _ : CharP F⟮X⟯ p := charP_of_injective_algebraMap (algebraMap F F⟮X⟯).injective p
  have _ : ExpChar F⟮X⟯ p := ExpChar.prime hp
  have hsub_ker : ∀ x : L, ffDeriv (F := F) (L := L) (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  constructor
  · intro hDz
    set E : Subfield L := (algebraMap F⟮X⟯ L).fieldRange
    set Lp : Subfield L := (frobenius L p).fieldRange
    set Ep : Subfield L := ((frobenius L p).comp (algebraMap F⟮X⟯ L)).fieldRange
    have hEpLp : Ep ≤ Lp := fun x ⟨h, hx⟩ => ⟨algebraMap F⟮X⟯ L h, hx⟩
    have hEpE : Ep ≤ E := fun x ⟨h, hx⟩ => ⟨h ^ p, by
      rw [← hx, RingHom.comp_apply, frobenius_def, map_pow]⟩
    have hLpKer : Lp ≤ kerDerivSubfield (F := F) (L := L) := fun x ⟨y, hy⟩ => by
      change ffDeriv (F := F) (L := L) x = 0
      rw [← hy, frobenius_def]
      exact hsub_ker y
    let _ : Algebra Ep Lp := (Subfield.inclusion hEpLp).toAlgebra
    let _ : Algebra Ep E := (Subfield.inclusion hEpE).toAlgebra
    let _ : Algebra Lp (kerDerivSubfield (F := F) (L := L)) :=
      (Subfield.inclusion hLpKer).toAlgebra
    have _ : IsScalarTower Ep Lp L := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower Ep E L := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower Lp (kerDerivSubfield (F := F) (L := L)) L :=
      IsScalarTower.of_algebraMap_eq' rfl
    -- Step 1: finrank E L = d and finrank Ep Lp = d where d = finrank F⟮X⟯ L > 0
    set d : ℕ := Module.finrank F⟮X⟯ L
    have hd_pos : 0 < d := Module.finrank_pos (R := F⟮X⟯) (M := L)
    let b := Module.finBasis F⟮X⟯ L
    have hfin_EL : Module.finrank E L = d := by
      have hli : LinearIndependent E (fun i : Fin d => b i) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hlift : ∀ i : Fin d, ∃ h : F⟮X⟯, (g i : L) = algebraMap F⟮X⟯ L h := fun i => by
          obtain ⟨h, hh⟩ := (g i).2
          exact ⟨h, hh.symm⟩
        choose h hh using hlift
        have hg' : ∑ i : Fin d, h i • b i = 0 := by
          rw [← hg]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def]
          exact congrArg (· * b i) (hh i).symm
        have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent h hg'
        intro i
        apply Subtype.ext
        rw [hh i, h0 i, map_zero]; rfl
      have hsp : Submodule.span E (Set.range (fun i : Fin d => b i)) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        rw [← b.sum_repr x]
        refine Submodule.sum_mem _ fun i _ => ?_
        have hmem : (⟨algebraMap F⟮X⟯ L (b.repr x i), ⟨b.repr x i, rfl⟩⟩ : E) • b i =
            b.repr x i • b i := by
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        rw [← hmem]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hbE : Module.Basis (Fin d) E L := Module.Basis.mk hli (le_of_eq hsp.symm)
      rw [Module.finrank_eq_card_basis hbE, Fintype.card_fin]
    have hfin_EpLp : Module.finrank Ep Lp = d := by
      let bp : Fin d → Lp := fun i => ⟨(b i) ^ p, ⟨b i, rfl⟩⟩
      have hLp_smul : ∀ (a : Ep) (x : Lp), Lp.subtype (a • x) = (a : L) * (x : L) := fun _ _ => by
        rw [Algebra.smul_def]; rfl
      have hli : LinearIndependent Ep bp := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hlift : ∀ i : Fin d, ∃ h : F⟮X⟯, (g i : L) = (algebraMap F⟮X⟯ L h) ^ p := fun i => by
          obtain ⟨h, hh⟩ := (g i).2
          exact ⟨h, by rw [← hh, RingHom.comp_apply, frobenius_def]⟩
        choose h hh using hlift
        have hsum0 : (∑ i : Fin d, h i • b i) ^ p = 0 := by
          rw [sum_pow_char]
          have hval := congrArg Lp.subtype hg
          simp only [map_zero, map_sum] at hval
          rw [← hval]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hLp_smul, Algebra.smul_def, mul_pow, hh i]
        have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent h
          (eq_zero_of_pow_eq_zero hsum0)
        intro i
        apply Subtype.ext
        rw [hh i, h0 i, map_zero, zero_pow hp.ne_zero]; rfl
      have hsp : Submodule.span Ep (Set.range bp) = ⊤ := by
        rw [eq_top_iff]
        intro ⟨y, ⟨x, hx⟩⟩ _
        have hy_eq : (⟨y, ⟨x, hx⟩⟩ : Lp) =
            ∑ i : Fin d,
              (⟨(algebraMap F⟮X⟯ L (b.repr x i)) ^ p, ⟨b.repr x i, rfl⟩⟩ : Ep) • bp i := by
          apply Subtype.ext
          change y = Lp.subtype (∑ i : Fin d,
            (⟨(algebraMap F⟮X⟯ L (b.repr x i)) ^ p, ⟨b.repr x i, rfl⟩⟩ : Ep) • bp i)
          rw [map_sum, ← hx, frobenius_def]
          conv_lhs => rw [← b.sum_repr x, sum_pow_char]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hLp_smul, Algebra.smul_def, mul_pow]
        rw [hy_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hbEp : Module.Basis (Fin d) Ep Lp := Module.Basis.mk hli (le_of_eq hsp.symm)
      rw [Module.finrank_eq_card_basis hbEp, Fintype.card_fin]
    -- Step 2: finrank Ep E = p via basis {1, X, ..., X^(p-1)}
    have hfin_EpE : Module.finrank Ep E = p := by
      let bX : Fin p → E := fun i =>
        ⟨(algebraMap F⟮X⟯ L RatFunc.X) ^ (i : ℕ), ⟨RatFunc.X ^ (i : ℕ), map_pow _ _ _⟩⟩
      have hli : LinearIndependent Ep bX := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hlift : ∀ i : Fin p, ∃ h : F⟮X⟯, (g i : L) = (algebraMap F⟮X⟯ L h) ^ p := fun i => by
          obtain ⟨h, hh⟩ := (g i).2
          exact ⟨h, by rw [← hh, RingHom.comp_apply, frobenius_def]⟩
        choose h hh using hlift
        have hsumRF : ∑ i : Fin p, (h i) ^ p * (RatFunc.X : F⟮X⟯) ^ (i : ℕ) = 0 := by
          apply (algebraMap F⟮X⟯ L).injective
          rw [map_sum, map_zero]
          have hval := congrArg E.subtype hg
          simp only [map_zero, map_sum] at hval
          rw [← hval]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hE_smul : E.subtype (g i • bX i) = (g i : L) * (bX i : L) := by
            rw [Algebra.smul_def]; rfl
          rw [hE_smul, map_mul, map_pow, map_pow, hh i]
        let q : Fin p → F[X] := fun i =>
          (h i).num * ∏ j ∈ Finset.univ.erase i, (h j).denom
        set D : F[X] := ∏ j : Fin p, (h j).denom
        have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _
        have hq_eq : ∀ i : Fin p,
            algebraMap F[X] F⟮X⟯ (q i) = algebraMap F[X] F⟮X⟯ D * h i := by
          intro i
          simp only [q, map_mul]
          set rn := (h i).num
          set rd := (h i).denom
          have hnd : algebraMap F[X] F⟮X⟯ rn / algebraMap F[X] F⟮X⟯ rd = h i :=
            RatFunc.num_div_denom (h i)
          have hsplit : D = rd * ∏ j ∈ Finset.univ.erase i, (h j).denom :=
            (Finset.mul_prod_erase Finset.univ (fun j => (h j).denom) (Finset.mem_univ i)).symm
          have hd0 : algebraMap F[X] F⟮X⟯ rd ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr (RatFunc.denom_ne_zero _)
          rw [hsplit, map_mul, mul_comm (algebraMap F[X] F⟮X⟯ rd), mul_assoc, ← hnd,
            mul_div_cancel₀ _ hd0, mul_comm]
        have hsumP : ∑ i : Fin p, (q i) ^ p * Polynomial.X ^ (i : ℕ) = 0 := by
          apply IsFractionRing.injective F[X] F⟮X⟯
          rw [map_sum, map_zero]
          have : ∑ i : Fin p, algebraMap F[X] F⟮X⟯ ((q i) ^ p * Polynomial.X ^ (i : ℕ)) =
              (algebraMap F[X] F⟮X⟯ D) ^ p *
                ∑ i : Fin p, (h i) ^ p * (RatFunc.X : F⟮X⟯) ^ (i : ℕ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, map_pow, map_pow, hq_eq i, mul_pow, RatFunc.algebraMap_X, mul_assoc]
          rw [this, hsumRF, mul_zero]
        intro i
        have hqi0 : q i = 0 := by
          ext m
          have hc0 := congrArg (fun f : F[X] => f.coeff (p * m + i)) hsumP
          rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
          have hterm : ∀ j : Fin p,
              ((q j) ^ p * Polynomial.X ^ (j : ℕ)).coeff (p * m + i) =
                if j = i then ((q i).coeff m) ^ p else 0 := by
            intro j
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte, Polynomial.coeff_mul_X_pow]
              rw [poly_pow_prime_coeff]
              simp [Nat.mul_div_cancel_left m hp.pos]
            · simp only [hji, ↓reduceIte]
              by_cases hle : (j : ℕ) ≤ p * m + i
              · rw [Polynomial.coeff_mul_X_pow' _ _ _]; simp only [hle, ↓reduceIte]
                rw [poly_pow_prime_coeff]
                have hndvd : ¬ (p ∣ p * m + i - j) := by
                  intro ⟨k, hk⟩
                  have h1 : p * m + i = p * k + j := by omega
                  have hmod := congrArg (· % p) h1
                  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt,
                    Nat.mod_eq_of_lt j.isLt] at hmod
                  exact hji (Fin.ext hmod.symm)
                simp [hndvd]
              · rw [Polynomial.coeff_mul_X_pow' _ _ _]; simp only [hle, ↓reduceIte]
          rw [Finset.sum_congr rfl fun j _ => hterm j] at hc0
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc0
          exact eq_zero_of_pow_eq_zero hc0
        have hhi0 : h i = 0 := by
          have h1 := hq_eq i
          rw [hqi0, map_zero] at h1
          have hDK : algebraMap F[X] F⟮X⟯ D ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr hD0
          exact (mul_eq_zero.mp h1.symm).resolve_left hDK
        apply Subtype.ext
        rw [hh i, hhi0, map_zero, zero_pow hp.ne_zero]; rfl
      have hsp : Submodule.span Ep (Set.range bX) = ⊤ := by
        have hroot : ∀ a : F, ∃ r : F, r ^ p = a := fun a => by
          have hdeg : (Polynomial.X ^ p - Polynomial.C a : F[X]).degree ≠ 0 := by
            rw [Polynomial.degree_X_pow_sub_C hp.pos a]
            exact_mod_cast hp.ne_zero
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
          exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
        choose rootF hrootF using hroot
        rw [eq_top_iff]
        intro ⟨y, ⟨h, hy⟩⟩ _
        set hn : F[X] := h.num
        set hd : F[X] := h.denom
        set R : F[X] := hn * hd ^ (p - 1)
        let S : Fin p → F[X] := fun i =>
          ∑ m ∈ Finset.range (R.natDegree + 1),
            Polynomial.monomial m (rootF (R.coeff (p * m + i)))
        have hR_eq : ∑ i : Fin p, (S i) ^ p * Polynomial.X ^ (i : ℕ) = R := by
          ext n
          rw [Polynomial.finsetSum_coeff]
          set i₀ : Fin p := ⟨n % p, Nat.mod_lt n hp.pos⟩
          have hterm : ∀ j : Fin p,
              ((S j) ^ p * Polynomial.X ^ (j : ℕ)).coeff n =
                if j = i₀ then R.coeff n else 0 := by
            intro j
            by_cases hj : j = i₀
            · subst hj
              simp only [↓reduceIte]
              have hle : (i₀ : ℕ) ≤ n := Nat.mod_le n p
              rw [Polynomial.coeff_mul_X_pow' _ _ _]
              simp only [hle, ↓reduceIte]
              rw [poly_pow_prime_coeff]
              have hsub : n - (i₀ : ℕ) = p * (n / p) := by
                have hi₀_val : (i₀ : ℕ) = n % p := rfl
                have := Nat.div_add_mod n p
                omega
              rw [hsub]
              simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp.pos]
              by_cases hlt : n / p < R.natDegree + 1
              · have hcoeff : (S i₀).coeff (n / p) = rootF (R.coeff (p * (n / p) + i₀)) := by
                  simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
                  rw [Finset.sum_eq_single (n / p)]
                  · simp
                  · intro b _ hb; simp [hb]
                  · intro h; exact absurd (Finset.mem_range.mpr hlt) h
                rw [hcoeff, hrootF, Nat.div_add_mod]
              · have hgt : R.natDegree < n := by
                  have hdiv := Nat.div_add_mod n p
                  have hge : R.natDegree + 1 ≤ n / p := Nat.le_of_not_lt hlt
                  have hmul : n / p ≤ p * (n / p) := Nat.le_mul_of_pos_left _ hp.pos
                  omega
                have hcoeff : (S i₀).coeff (n / p) = 0 := by
                  simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
                  refine Finset.sum_eq_zero fun b hb => ?_
                  have : b ≠ n / p := fun heq => hlt (heq ▸ Finset.mem_range.mp hb)
                  simp [this]
                rw [hcoeff, zero_pow hp.ne_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            · simp only [hj, ↓reduceIte]
              by_cases hle : (j : ℕ) ≤ n
              · rw [Polynomial.coeff_mul_X_pow' _ _ _]
                simp only [hle, ↓reduceIte]
                rw [poly_pow_prime_coeff]
                have hndvd : ¬ (p ∣ n - j) := by
                  intro ⟨k, hk⟩
                  have h1 : n = p * k + j := by omega
                  have hmod := congrArg (· % p) h1
                  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at hmod
                  exact hj (Fin.ext hmod.symm)
                simp [hndvd]
              · rw [Polynomial.coeff_mul_X_pow' _ _ _]; simp only [hle, ↓reduceIte]
          rw [Finset.sum_congr rfl fun j _ => hterm j]
          simp
        have hdK : algebraMap F[X] F⟮X⟯ hd ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective F[X] F⟮X⟯)).mpr (RatFunc.denom_ne_zero h)
        have hh_eq : h = ∑ i : Fin p,
            (algebraMap F[X] F⟮X⟯ (S i) / algebraMap F[X] F⟮X⟯ hd) ^ p *
              (RatFunc.X : F⟮X⟯) ^ (i : ℕ) := by
          have hnd : algebraMap F[X] F⟮X⟯ hn / algebraMap F[X] F⟮X⟯ hd = h :=
            RatFunc.num_div_denom h
          have h1 : h = algebraMap F[X] F⟮X⟯ R / (algebraMap F[X] F⟮X⟯ hd) ^ p := by
            rw [← hnd, show R = hn * hd ^ (p - 1) from rfl, map_mul, map_pow]
            have hpow : (algebraMap F[X] F⟮X⟯ hd) ^ p =
                algebraMap F[X] F⟮X⟯ hd * (algebraMap F[X] F⟮X⟯ hd) ^ (p - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
            rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ hdK)]
          rw [h1, ← hR_eq, map_sum, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X, div_pow, ← div_eq_mul_inv,
            div_mul_eq_mul_div]
        have hy_eq : (⟨y, ⟨h, hy⟩⟩ : E) = ∑ i : Fin p,
            (⟨(algebraMap F⟮X⟯ L (algebraMap F[X] F⟮X⟯ (S i) / algebraMap F[X] F⟮X⟯ hd)) ^ p,
              ⟨_, rfl⟩⟩ : Ep) • bX i := by
          apply Subtype.ext
          change y = E.subtype (∑ i : Fin p,
            (⟨(algebraMap F⟮X⟯ L (algebraMap F[X] F⟮X⟯ (S i) / algebraMap F[X] F⟮X⟯ hd)) ^ p,
              ⟨_, rfl⟩⟩ : Ep) • bX i)
          rw [map_sum, ← hy, hh_eq, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change algebraMap F⟮X⟯ L _ = _
          rw [map_mul, map_pow, map_pow]; rfl
        rw [hy_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hbX : Module.Basis (Fin p) Ep E := Module.Basis.mk hli (le_of_eq hsp.symm)
      rw [Module.finrank_eq_card_basis hbX, Fintype.card_fin]
    -- Step 3: Tower law gives finrank Lp L = p, hence kerDerivSubfield = Lp
    have htower1 : Module.finrank Ep Lp * Module.finrank Lp L = Module.finrank Ep L :=
      Module.finrank_mul_finrank Ep Lp L
    have htower2 : Module.finrank Ep E * Module.finrank E L = Module.finrank Ep L :=
      Module.finrank_mul_finrank Ep E L
    rw [hfin_EpLp] at htower1
    rw [hfin_EpE, hfin_EL] at htower2
    have hfin_LpL : Module.finrank Lp L = p :=
      Nat.eq_of_mul_eq_mul_left hd_pos (htower1.trans (htower2.symm.trans (Nat.mul_comm p d)))
    have htower3 : Module.finrank Lp (kerDerivSubfield (F := F) (L := L)) *
        Module.finrank (kerDerivSubfield (F := F) (L := L)) L = p := by
      rw [Module.finrank_mul_finrank Lp (kerDerivSubfield (F := F) (L := L)) L, hfin_LpL]
    have hne1 : Module.finrank (kerDerivSubfield (F := F) (L := L)) L ≠ 1 := by
      intro h1
      have hXmem : algebraMap F⟮X⟯ L RatFunc.X ∈ kerDerivSubfield (F := F) (L := L) :=
        mem_subfield_of_finrank_eq_one _ h1 _
      have hX0 : ffDeriv (F := F) (L := L) (algebraMap F⟮X⟯ L RatFunc.X) = 0 := hXmem
      rw [ffDeriv_X] at hX0
      exact one_ne_zero hX0
    have hdvd : Module.finrank (kerDerivSubfield (F := F) (L := L)) L ∣ p :=
      ⟨Module.finrank Lp (kerDerivSubfield (F := F) (L := L)), by rw [mul_comm, htower3]⟩
    have hkerL_p : Module.finrank (kerDerivSubfield (F := F) (L := L)) L = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
    have hLpKer1 : Module.finrank Lp (kerDerivSubfield (F := F) (L := L)) = 1 := by
      rw [hkerL_p] at htower3
      exact Nat.eq_of_mul_eq_mul_right hp.pos (htower3.trans (one_mul p).symm)
    -- Any element of kerDerivSubfield lies in Lp
    have _ : Module.Finite Lp (kerDerivSubfield (F := F) (L := L)) :=
      Module.finite_of_finrank_pos (by omega)
    let b1 : Module.Basis (Fin 1) Lp (kerDerivSubfield (F := F) (L := L)) :=
      Module.finBasisOfFinrankEq Lp (kerDerivSubfield (F := F) (L := L)) hLpKer1
    have hrep1 : (b1.repr 1 0 : Lp) • b1 0 = (1 : kerDerivSubfield (F := F) (L := L)) := by
      have := b1.sum_repr 1; simpa only [Fin.sum_univ_one] using this
    have hrepz : (b1.repr ⟨z, hDz⟩ 0 : Lp) • b1 0 = ⟨z, hDz⟩ := by
      have := b1.sum_repr ⟨z, hDz⟩; simpa only [Fin.sum_univ_one] using this
    have hc0 : b1.repr 1 0 ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hrep1; exact zero_ne_one hrep1
    have hb0 : b1 0 = ((b1.repr 1 0)⁻¹ : Lp) • (1 : kerDerivSubfield (F := F) (L := L)) :=
      calc
        b1 0 = (1 : Lp) • b1 0 := (one_smul _ _).symm
        _ = ((b1.repr 1 0)⁻¹ * b1.repr 1 0) • b1 0 := by rw [inv_mul_cancel₀ hc0]
        _ = ((b1.repr 1 0)⁻¹ : Lp) • ((b1.repr 1 0 : Lp) • b1 0) := mul_smul _ _ _
        _ = ((b1.repr 1 0)⁻¹ : Lp) • (1 : kerDerivSubfield (F := F) (L := L)) := by rw [hrep1]
    rw [hb0, smul_smul] at hrepz
    have hzLp : z ∈ Lp := by
      have hval := congrArg Subtype.val hrepz
      change ((b1.repr ⟨z, hDz⟩ 0 * (b1.repr 1 0)⁻¹ : Lp) : L) * 1 = z at hval
      rw [mul_one] at hval
      rw [← hval]
      exact (b1.repr ⟨z, hDz⟩ 0 * (b1.repr 1 0)⁻¹).2
    obtain ⟨y, hy⟩ := hzLp
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact hsub_ker y

end DerivKernel

end FunctionField
