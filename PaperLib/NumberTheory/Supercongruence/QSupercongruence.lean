module

public import PaperLib.Algebra.Polynomial.SymmetricLaurent
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational-Function $q$-Congruences, Creative Microscoping, and Cyclotomic Descent

Algebraic infrastructure for Guo--Zudilin creative microscoping of $q$-supercongruences in the
rational function field $\mathbb{Q}(q)$ (`RatFunc ℚ`) over integer-polynomial moduli
$P(q) \in \mathbb{Z}[q]$ (`Polynomial ℤ`), symmetric paired $q$-Pochhammer deformations in
`LaurentPolynomial`, cyclotomic denominator coprimality in $\mathbb{Z}[q]$, and the prime $q \to 1$
specialization to $p$-adic rational congruences (`Rat.QModEq`):

1. **Embeddings of `Polynomial ℤ` and `LaurentPolynomial ℤ` into `RatFunc ℚ`
   (`Polynomial.toRatFuncInt`, `LaurentPolynomial.toRatFuncInt`)**:
   injective ring/algebra homomorphisms sending `X` and `T k` to `RatFunc.X` and `RatFunc.X ^ k`
   compatibly with `Polynomial.toLaurent`.
2. **Rational-function modular arithmetic over `ℤ[X]`
   (`RatFunc.IsModIntegralInt`, `RatFunc.IsModZeroInt`, `RatFunc.ModEqInt`)**:
   characterizes $P(q)$-integrality and congruence modulo $P(q)$ in `RatFunc ℚ` via representations
   $A_1 / A_2$ with $A_1, A_2 \in \mathbb{Z}[X]$, $A_2 \ne 0$, $P \mid A_1$, and
   `IsRelPrime P A₂`, establishing subring/ideal closure, congruence compatibility, and
   non-degeneracy $1 \not\equiv 0 \pmod{\Phi_n(q)^2}$.
3. **Creative microscoping in Laurent polynomial rings
   (`LaurentPolynomial.microscopeModulus`, `LaurentPolynomial.pairedQPochhammer`)**:
   proves the exact two-root divisibility criterion
   `(T 1 - C u) * (1 - C u * T 1) ∣ f ↔ f(u) = 0 ∧ f(u⁻¹) = 0` over any integral domain for units
   $u \ne u^{-1}$, single-root descent for symmetric Laurent polynomials, $(1 - u)^2 \mid f(1)$
   upon evaluating at $T = 1$, and symmetry and specialization laws for paired $q$-Pochhammer
   products $(a x, x / a; b)_j$.
4. **Cyclotomic coprimality in `ℤ[X]`, microscope descent, and $q \to 1$ specialization**:
   proves relative primality of $\Phi_n(X)$ with $X$, $1 - X^k$ ($n \nmid k$), $1 + X^k$ ($n$ odd),
   and odd-index $q$-Pochhammer symbols in base $X^2$; descends microscope divisibility in
   $(\mathbb{Z}[q, q^{-1}])[a, a^{-1}]$ to `RatFunc.ModEqInt (cyclotomic n ℤ ^ 2)`; and specializes
   congruences modulo $\Phi_p(q)^2$ at $q = 1$ to `Rat.QModEq (p ^ 2)` together with the sharpness
   counterexample $\Phi_3(q)^2 / (q + 2)$ at $p = 3$.

## Main declarations

* `Polynomial.toRatFuncInt`, `Polynomial.toRatFuncInt_injective`,
  `LaurentPolynomial.toRatFuncInt`, `LaurentPolynomial.toRatFuncInt_injective`
* `RatFunc.IsModIntegralInt`, `RatFunc.IsModZeroInt`, `RatFunc.ModEqInt`,
  `RatFunc.not_isModZeroInt_one_of_not_isUnit`, `RatFunc.not_modEqInt_cyclotomic_sq_one_zero`
* `LaurentPolynomial.microscopeModulus`, `LaurentPolynomial.microscopeModulus_dvd_iff`,
  `LaurentPolynomial.microscopeModulus_dvd_of_isSymmetric`,
  `LaurentPolynomial.one_sub_sq_dvd_evalOne_of_microscopeModulus_dvd`,
  `LaurentPolynomial.pairedQPochhammer`, `LaurentPolynomial.isSymmetric_pairedQPochhammer`,
  `LaurentPolynomial.evalOne_pairedQPochhammer`
* `Polynomial.isRelPrime_cyclotomic_X`, `Polynomial.isRelPrime_cyclotomic_one_sub_X_pow`,
  `Polynomial.isRelPrime_cyclotomic_one_add_X_pow`,
  `Polynomial.isRelPrime_cyclotomic_qPochhammer_X_sq`,
  `Polynomial.isRelPrime_cyclotomic_qPochhammer_neg_X_sq`,
  `Polynomial.isRelPrime_cyclotomic_qPochhammer_neg_X`,
  `Polynomial.isRelPrime_cyclotomic_qPochhammer_X`,
  `Polynomial.isRelPrime_cyclotomic_qPochhammer_X_even_pow`
* `RatFunc.isModZeroInt_cyclotomic_sq_of_microscope`,
  `RatFunc.modEqInt_cyclotomic_sq_of_microscope`,
  `RatFunc.qModEq_prime_sq_of_modEqInt_cyclotomic_sq`,
  `RatFunc.qModEq_prime_sq_of_modEqInt_cyclotomic_sq_eq_div`,
  `RatFunc.not_qModEq_nine_cyclotomic_three_sq_div_X_add_two`
-/

public section

/-! ### Embeddings of `Polynomial ℤ` and `LaurentPolynomial ℤ` into `RatFunc ℚ` -/

namespace Polynomial

/-- Canonical `ℤ`-algebra embedding of integer polynomials `ℤ[X]` into the rational function field
`RatFunc ℚ` sending `X` to `RatFunc.X`. -/
@[expose]
noncomputable def toRatFuncInt : Polynomial ℤ →ₐ[ℤ] RatFunc ℚ :=
  Polynomial.aeval RatFunc.X

/-- Unapplied definitional equation for `Polynomial.toRatFuncInt`. -/
theorem toRatFuncInt_def :
    Polynomial.toRatFuncInt = Polynomial.aeval (R := ℤ) (RatFunc.X : RatFunc ℚ) := rfl

/-- Pointwise evaluation equation for `Polynomial.toRatFuncInt`. -/
theorem toRatFuncInt_apply (p : Polynomial ℤ) :
    Polynomial.toRatFuncInt p = Polynomial.aeval (RatFunc.X : RatFunc ℚ) p := rfl

@[simp, grind =]
theorem toRatFuncInt_X : Polynomial.toRatFuncInt Polynomial.X = RatFunc.X := by
  rw [toRatFuncInt_apply, aeval_X]

/-- Constant integer polynomials map to their integer casts in `RatFunc ℚ`. -/
@[grind =]
theorem toRatFuncInt_C (a : ℤ) : Polynomial.toRatFuncInt (Polynomial.C a) = (a : RatFunc ℚ) := by
  rw [toRatFuncInt_apply, aeval_C, eq_intCast]

/-- Integer casts in `Polynomial ℤ` map to integer casts in `RatFunc ℚ`. -/
@[grind =]
theorem toRatFuncInt_intCast (a : ℤ) :
    Polynomial.toRatFuncInt (a : Polynomial ℤ) = (a : RatFunc ℚ) :=
  map_intCast Polynomial.toRatFuncInt a

/-- Natural-number casts in `Polynomial ℤ` map to natural-number casts in `RatFunc ℚ`. -/
@[grind =]
theorem toRatFuncInt_natCast (n : ℕ) :
    Polynomial.toRatFuncInt (n : Polynomial ℤ) = (n : RatFunc ℚ) :=
  map_natCast Polynomial.toRatFuncInt n

private lemma toRatFuncInt_eq_algebraMap_map (p : Polynomial ℤ) :
    Polynomial.toRatFuncInt p =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, toRatFuncInt_C, toRatFuncInt_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    simp

/-- The canonical map `Polynomial.toRatFuncInt : Polynomial ℤ →ₐ[ℤ] RatFunc ℚ` is injective. -/
theorem toRatFuncInt_injective : Function.Injective Polynomial.toRatFuncInt := fun _ _ hpq ↦
  Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective <|
    RatFunc.algebraMap_injective ℚ
      ((toRatFuncInt_eq_algebraMap_map _).symm.trans (hpq.trans (toRatFuncInt_eq_algebraMap_map _)))

@[simp, grind =]
theorem toRatFuncInt_eq_zero_iff {p : Polynomial ℤ} : Polynomial.toRatFuncInt p = 0 ↔ p = 0 :=
  map_eq_zero_iff Polynomial.toRatFuncInt toRatFuncInt_injective

/-- Nonzero integer polynomials remain nonzero in `RatFunc ℚ`. -/
theorem toRatFuncInt_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) : Polynomial.toRatFuncInt p ≠ 0 :=
  toRatFuncInt_eq_zero_iff.not.mpr hp

end Polynomial

namespace LaurentPolynomial

/-- Canonical ring embedding of integer Laurent polynomials `ℤ[T;T⁻¹]` into `RatFunc ℚ` sending
`T k` to `RatFunc.X ^ k`. -/
@[expose]
noncomputable def toRatFuncInt : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- Unapplied definitional equation for `LaurentPolynomial.toRatFuncInt`. -/
theorem toRatFuncInt_def : LaurentPolynomial.toRatFuncInt =
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) :=
  rfl

theorem toRatFuncInt_apply (f : LaurentPolynomial ℤ) : LaurentPolynomial.toRatFuncInt f =
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) f := rfl

@[simp, grind =]
theorem toRatFuncInt_T (k : ℤ) :
    LaurentPolynomial.toRatFuncInt (LaurentPolynomial.T k) = RatFunc.X ^ k := by
  rw [toRatFuncInt_apply, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- Constant integer Laurent polynomials map to their integer casts in `RatFunc ℚ`. -/
@[grind =]
theorem toRatFuncInt_C (a : ℤ) :
    LaurentPolynomial.toRatFuncInt (LaurentPolynomial.C a) = (a : RatFunc ℚ) := by
  rw [toRatFuncInt_apply, LaurentPolynomial.eval₂_C]; rfl

@[simp, grind =]
theorem toRatFuncInt_toLaurent (p : Polynomial ℤ) :
    LaurentPolynomial.toRatFuncInt p.toLaurent = Polynomial.toRatFuncInt p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, map_mul,
      toRatFuncInt_C, toRatFuncInt_T, zpow_natCast, map_mul, map_pow, Polynomial.toRatFuncInt_C,
      Polynomial.toRatFuncInt_X]

/-- The canonical ring homomorphism `LaurentPolynomial.toRatFuncInt` is injective. -/
theorem toRatFuncInt_injective : Function.Injective LaurentPolynomial.toRatFuncInt := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hp0 : p = 0 := Polynomial.toRatFuncInt_eq_zero_iff.mp <| by
    rw [← toRatFuncInt_toLaurent, hp, map_mul, hf, zero_mul]
  rw [hp0, map_zero] at hp
  have hmul := congrArg (· * LaurentPolynomial.T (-(n : ℤ))) hp.symm
  rwa [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one,
    zero_mul] at hmul

@[simp, grind =]
theorem toRatFuncInt_eq_zero_iff {f : LaurentPolynomial ℤ} :
    LaurentPolynomial.toRatFuncInt f = 0 ↔ f = 0 :=
  map_eq_zero_iff LaurentPolynomial.toRatFuncInt toRatFuncInt_injective

end LaurentPolynomial

/-! ### Rational-Function Modular Arithmetic over `ℤ[X]` -/

namespace RatFunc

/-- A rational function `R : RatFunc ℚ` is $P(X)$-integral over `ℤ[X]` (`IsModIntegralInt P R`) if
`R = A₁ / A₂` for integer polynomials `A₁, A₂ : Polynomial ℤ` with `A₂ ≠ 0` and
`IsRelPrime P A₂`. -/
@[expose]
def IsModIntegralInt (P : Polynomial ℤ) (R : RatFunc ℚ) : Prop :=
  ∃ A₁ A₂ : Polynomial ℤ,
    A₂ ≠ 0 ∧ R = Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂ ∧ IsRelPrime P A₂

/-- Definitional unfolding of `RatFunc.IsModIntegralInt`. -/
theorem isModIntegralInt_def (P : Polynomial ℤ) (R : RatFunc ℚ) :
    IsModIntegralInt P R = (∃ A₁ A₂ : Polynomial ℤ,
      A₂ ≠ 0 ∧ R = Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂ ∧ IsRelPrime P A₂) :=
  rfl

theorem isModIntegralInt_iff {P : Polynomial ℤ} {R : RatFunc ℚ} :
    IsModIntegralInt P R ↔ ∃ A₁ A₂ : Polynomial ℤ,
      A₂ ≠ 0 ∧ R = Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂ ∧ IsRelPrime P A₂ :=
  Iff.rfl

/-- A rational function `R : RatFunc ℚ` vanishes modulo `P : Polynomial ℤ` over `ℤ[X]`
(`IsModZeroInt P R`) if `R = A₁ / A₂` for `A₁, A₂ : Polynomial ℤ` with `A₂ ≠ 0`, `P ∣ A₁`, and
`IsRelPrime P A₂`. -/
@[expose]
def IsModZeroInt (P : Polynomial ℤ) (R : RatFunc ℚ) : Prop :=
  ∃ A₁ A₂ : Polynomial ℤ,
    A₂ ≠ 0 ∧ R = Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂ ∧
      P ∣ A₁ ∧ IsRelPrime P A₂

/-- Definitional unfolding of `RatFunc.IsModZeroInt`. -/
theorem isModZeroInt_def (P : Polynomial ℤ) (R : RatFunc ℚ) :
    IsModZeroInt P R = (∃ A₁ A₂ : Polynomial ℤ,
      A₂ ≠ 0 ∧ R = Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂ ∧
        P ∣ A₁ ∧ IsRelPrime P A₂) := rfl

theorem isModZeroInt_iff {P : Polynomial ℤ} {R : RatFunc ℚ} :
    IsModZeroInt P R ↔ ∃ A₁ A₂ : Polynomial ℤ,
      A₂ ≠ 0 ∧ R = Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂ ∧
        P ∣ A₁ ∧ IsRelPrime P A₂ := Iff.rfl

/-- Two rational functions `A, B : RatFunc ℚ` are congruent modulo `P : Polynomial ℤ` over `ℤ[X]`
(`ModEqInt P A B`) if `A - B` satisfies `IsModZeroInt P (A - B)`. -/
@[expose]
def ModEqInt (P : Polynomial ℤ) (A B : RatFunc ℚ) : Prop :=
  IsModZeroInt P (A - B)

/-- Definitional unfolding of `RatFunc.ModEqInt`. -/
theorem modEqInt_def (P : Polynomial ℤ) (A B : RatFunc ℚ) :
    ModEqInt P A B = IsModZeroInt P (A - B) := rfl

theorem modEqInt_iff {P : Polynomial ℤ} {A B : RatFunc ℚ} :
    ModEqInt P A B ↔ IsModZeroInt P (A - B) := Iff.rfl

/-- Every rational function vanishing modulo `P` over `ℤ[X]` is `P`-integral over `ℤ[X]`. -/
theorem IsModZeroInt.isModIntegralInt {P : Polynomial ℤ} {R : RatFunc ℚ}
    (h : IsModZeroInt P R) : IsModIntegralInt P R :=
  let ⟨A₁, A₂, hA₂, hR, _, hCop⟩ := h; ⟨A₁, A₂, hA₂, hR, hCop⟩

/-- Every embedded integer polynomial `Polynomial.toRatFuncInt A` is `P`-integral over `ℤ[X]`. -/
theorem isModIntegralInt_toRatFuncInt (P A : Polynomial ℤ) :
    IsModIntegralInt P (Polynomial.toRatFuncInt A) :=
  ⟨A, 1, one_ne_zero, by simp, isRelPrime_one_right⟩

/-- `0 : RatFunc ℚ` is `P`-integral over `ℤ[X]` for every `P`. -/
theorem isModIntegralInt_zero (P : Polynomial ℤ) : IsModIntegralInt P 0 := by
  simpa using isModIntegralInt_toRatFuncInt P 0

/-- `1 : RatFunc ℚ` is `P`-integral over `ℤ[X]` for every `P`. -/
theorem isModIntegralInt_one (P : Polynomial ℤ) : IsModIntegralInt P 1 := by
  simpa using isModIntegralInt_toRatFuncInt P 1

/-- Negation preserves `RatFunc.IsModIntegralInt`. -/
theorem IsModIntegralInt.neg {P : Polynomial ℤ} {R : RatFunc ℚ}
    (h : IsModIntegralInt P R) : IsModIntegralInt P (-R) :=
  let ⟨A₁, A₂, hA₂, hR, hCop⟩ := h
  ⟨-A₁, A₂, hA₂, by rw [hR, map_neg, neg_div], hCop⟩

/-- Addition preserves `RatFunc.IsModIntegralInt`. -/
theorem IsModIntegralInt.add {P : Polynomial ℤ} {R S : RatFunc ℚ}
    (hR : IsModIntegralInt P R) (hS : IsModIntegralInt P S) : IsModIntegralInt P (R + S) := by
  obtain ⟨A₁, A₂, hA₂, rfl, hCopA⟩ := hR
  obtain ⟨B₁, B₂, hB₂, rfl, hCopB⟩ := hS
  refine ⟨A₁ * B₂ + B₁ * A₂, A₂ * B₂, mul_ne_zero hA₂ hB₂, ?_, hCopA.mul_right hCopB⟩
  rw [div_add_div _ _ (Polynomial.toRatFuncInt_ne_zero hA₂)
    (Polynomial.toRatFuncInt_ne_zero hB₂), map_add, map_mul, map_mul, map_mul]; ring

/-- Subtraction preserves `RatFunc.IsModIntegralInt`. -/
theorem IsModIntegralInt.sub {P : Polynomial ℤ} {R S : RatFunc ℚ}
    (hR : IsModIntegralInt P R) (hS : IsModIntegralInt P S) : IsModIntegralInt P (R - S) :=
  sub_eq_add_neg R S ▸ hR.add hS.neg

/-- Multiplication preserves `RatFunc.IsModIntegralInt`. -/
theorem IsModIntegralInt.mul {P : Polynomial ℤ} {R S : RatFunc ℚ}
    (hR : IsModIntegralInt P R) (hS : IsModIntegralInt P S) : IsModIntegralInt P (R * S) := by
  obtain ⟨A₁, A₂, hA₂, rfl, hCopA⟩ := hR; obtain ⟨B₁, B₂, hB₂, rfl, hCopB⟩ := hS
  exact ⟨A₁ * B₁, A₂ * B₂, mul_ne_zero hA₂ hB₂, by rw [div_mul_div_comm, map_mul, map_mul],
    hCopA.mul_right hCopB⟩

/-- Natural powers preserve `RatFunc.IsModIntegralInt`. -/
theorem IsModIntegralInt.pow {P : Polynomial ℤ} {R : RatFunc ℚ}
    (hR : IsModIntegralInt P R) (n : ℕ) : IsModIntegralInt P (R ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isModIntegralInt_one P
  | succ n ih => rw [pow_succ]; exact ih.mul hR

/-- Finite sums preserve `RatFunc.IsModIntegralInt`. -/
theorem isModIntegralInt_sum {ι : Type*} {P : Polynomial ℤ} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, IsModIntegralInt P (f i)) : IsModIntegralInt P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isModIntegralInt_zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite products preserve `RatFunc.IsModIntegralInt`. -/
theorem isModIntegralInt_prod {ι : Type*} {P : Polynomial ℤ} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, IsModIntegralInt P (f i)) : IsModIntegralInt P (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isModIntegralInt_one P
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `0 : RatFunc ℚ` vanishes modulo `P` over `ℤ[X]` for every `P`. -/
theorem isModZeroInt_zero (P : Polynomial ℤ) : IsModZeroInt P 0 :=
  ⟨0, 1, one_ne_zero, by simp, dvd_zero P, isRelPrime_one_right⟩

/-- Negation preserves `RatFunc.IsModZeroInt`. -/
theorem IsModZeroInt.neg {P : Polynomial ℤ} {R : RatFunc ℚ}
    (h : IsModZeroInt P R) : IsModZeroInt P (-R) :=
  let ⟨A₁, A₂, hA₂, hR, hDvd, hCop⟩ := h
  ⟨-A₁, A₂, hA₂, by rw [hR, map_neg, neg_div], dvd_neg.mpr hDvd, hCop⟩

/-- Addition preserves `RatFunc.IsModZeroInt`. -/
theorem IsModZeroInt.add {P : Polynomial ℤ} {R S : RatFunc ℚ}
    (hR : IsModZeroInt P R) (hS : IsModZeroInt P S) : IsModZeroInt P (R + S) := by
  obtain ⟨A₁, A₂, hA₂, rfl, hDvdA, hCopA⟩ := hR; obtain ⟨B₁, B₂, hB₂, rfl, hDvdB, hCopB⟩ := hS
  refine ⟨A₁ * B₂ + B₁ * A₂, A₂ * B₂, mul_ne_zero hA₂ hB₂, ?_,
    dvd_add (dvd_mul_of_dvd_left hDvdA B₂) (dvd_mul_of_dvd_left hDvdB A₂),
    hCopA.mul_right hCopB⟩
  rw [div_add_div _ _ (Polynomial.toRatFuncInt_ne_zero hA₂)
    (Polynomial.toRatFuncInt_ne_zero hB₂), map_add, map_mul, map_mul, map_mul]; ring

/-- Subtraction preserves `RatFunc.IsModZeroInt`. -/
theorem IsModZeroInt.sub {P : Polynomial ℤ} {R S : RatFunc ℚ}
    (hR : IsModZeroInt P R) (hS : IsModZeroInt P S) : IsModZeroInt P (R - S) :=
  sub_eq_add_neg R S ▸ hR.add hS.neg

/-- Left multiplication by a `P`-integral rational function preserves `RatFunc.IsModZeroInt`. -/
theorem IsModZeroInt.mul_left {P : Polynomial ℤ} {C R : RatFunc ℚ}
    (hC : IsModIntegralInt P C) (hR : IsModZeroInt P R) : IsModZeroInt P (C * R) := by
  obtain ⟨C₁, C₂, hC₂, rfl, hCopC⟩ := hC; obtain ⟨A₁, A₂, hA₂, rfl, hDvdA, hCopA⟩ := hR
  exact ⟨C₁ * A₁, C₂ * A₂, mul_ne_zero hC₂ hA₂, by rw [div_mul_div_comm, map_mul, map_mul],
    dvd_mul_of_dvd_right hDvdA C₁, hCopC.mul_right hCopA⟩

/-- Right multiplication by a `P`-integral rational function preserves `RatFunc.IsModZeroInt`. -/
theorem IsModZeroInt.mul_right {P : Polynomial ℤ} {C R : RatFunc ℚ}
    (hC : IsModIntegralInt P C) (hR : IsModZeroInt P R) : IsModZeroInt P (R * C) :=
  mul_comm R C ▸ hR.mul_left hC

/-- `RatFunc.ModEqInt P` is reflexive. -/
@[refl]
theorem ModEqInt.refl (P : Polynomial ℤ) (A : RatFunc ℚ) : ModEqInt P A A := by
  rw [modEqInt_def, sub_self]; exact isModZeroInt_zero P

/-- `RatFunc.ModEqInt P` is symmetric. -/
@[symm]
theorem ModEqInt.symm {P : Polynomial ℤ} {A B : RatFunc ℚ} (h : ModEqInt P A B) :
    ModEqInt P B A := by rw [modEqInt_def, ← neg_sub]; exact h.neg

/-- `RatFunc.ModEqInt P` is transitive. -/
@[trans]
theorem ModEqInt.trans {P : Polynomial ℤ} {A B C : RatFunc ℚ}
    (h₁ : ModEqInt P A B) (h₂ : ModEqInt P B C) : ModEqInt P A C := by
  rw [modEqInt_def, show A - C = (A - B) + (B - C) by ring]; exact h₁.add h₂

/-- Negation preserves `RatFunc.ModEqInt P`. -/
theorem ModEqInt.neg {P : Polynomial ℤ} {A B : RatFunc ℚ} (h : ModEqInt P A B) :
    ModEqInt P (-A) (-B) := by
  rw [modEqInt_def, show -A - -B = -(A - B) by ring]; exact IsModZeroInt.neg h

/-- Addition preserves `RatFunc.ModEqInt P`. -/
theorem ModEqInt.add {P : Polynomial ℤ} {A₁ B₁ A₂ B₂ : RatFunc ℚ}
    (h₁ : ModEqInt P A₁ B₁) (h₂ : ModEqInt P A₂ B₂) : ModEqInt P (A₁ + A₂) (B₁ + B₂) := by
  rw [modEqInt_def, show (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) by ring]
  exact IsModZeroInt.add h₁ h₂

/-- Subtraction preserves `RatFunc.ModEqInt P`. -/
theorem ModEqInt.sub {P : Polynomial ℤ} {A₁ B₁ A₂ B₂ : RatFunc ℚ}
    (h₁ : ModEqInt P A₁ B₁) (h₂ : ModEqInt P A₂ B₂) : ModEqInt P (A₁ - A₂) (B₁ - B₂) := by
  rw [modEqInt_def, show (A₁ - A₂) - (B₁ - B₂) = (A₁ - B₁) - (A₂ - B₂) by ring]
  exact IsModZeroInt.sub h₁ h₂

/-- Product of `RatFunc.ModEqInt P` congruences between `P`-integral rational functions. -/
theorem ModEqInt.mul {P : Polynomial ℤ} {A₁ B₁ A₂ B₂ : RatFunc ℚ}
    (hA₁ : IsModIntegralInt P A₁) (hB₂ : IsModIntegralInt P B₂)
    (h₁ : ModEqInt P A₁ B₁) (h₂ : ModEqInt P A₂ B₂) : ModEqInt P (A₁ * A₂) (B₁ * B₂) := by
  rw [modEqInt_def, show A₁ * A₂ - B₁ * B₂ = A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂ by ring]
  exact (IsModZeroInt.mul_left hA₁ h₂).add (IsModZeroInt.mul_right hB₂ h₁)

/-- Finite sums preserve `RatFunc.ModEqInt P`. -/
theorem ModEqInt.sum {ι : Type*} {P : Polynomial ℤ} (s : Finset ι) {f g : ι → RatFunc ℚ}
    (h : ∀ i ∈ s, ModEqInt P (f i) (g i)) : ModEqInt P (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Congruence to `0` modulo `P` over `ℤ[X]` coincides with `RatFunc.IsModZeroInt P`. -/
theorem modEqInt_zero_iff {P : Polynomial ℤ} {A : RatFunc ℚ} :
    ModEqInt P A 0 ↔ IsModZeroInt P A := by rw [modEqInt_def, sub_zero]

/-- Explicit fractional constructor for `RatFunc.ModEqInt P A B`. -/
theorem modEqInt_of_eq_div {P A₁ A₂ : Polynomial ℤ} {A B : RatFunc ℚ}
    (hA₂ : A₂ ≠ 0) (hEq : A - B = Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂)
    (hDvd : P ∣ A₁) (hCop : IsRelPrime P A₂) : ModEqInt P A B := ⟨A₁, A₂, hA₂, hEq, hDvd, hCop⟩

/-- Non-degeneracy: for any non-unit modulus `P : Polynomial ℤ`, `1` does not vanish modulo `P`
over `ℤ[X]`. -/
theorem not_isModZeroInt_one_of_not_isUnit {P : Polynomial ℤ} (hP : ¬ IsUnit P) :
    ¬ RatFunc.IsModZeroInt P 1 := fun ⟨_, A₂, hA₂, hEq, hDvd, hCop⟩ ↦
  have hMul : Polynomial.toRatFuncInt A₂ = Polynomial.toRatFuncInt _ := by
    simpa using (eq_div_iff (Polynomial.toRatFuncInt_ne_zero hA₂)).mp hEq
  hP (hCop.isUnit_of_dvd (Polynomial.toRatFuncInt_injective hMul ▸ hDvd))

/-- Non-degeneracy modulo squared cyclotomic polynomials: for every `n ≥ 1`,
`1` is not congruent to `0` modulo `Φ_n(X)^2` in `RatFunc ℚ`. -/
theorem not_modEqInt_cyclotomic_sq_one_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ RatFunc.ModEqInt (Polynomial.cyclotomic n ℤ ^ 2) 1 0 :=
  modEqInt_zero_iff.not.mpr <| not_isModZeroInt_one_of_not_isUnit fun hUnit ↦
    (Polynomial.cyclotomic.irreducible hn).not_isUnit ((isUnit_pow_iff (by decide)).mp hUnit)

end RatFunc

/-! ### Creative Microscoping in `LaurentPolynomial` -/

namespace LaurentPolynomial

section CommRing

variable {S : Type*} [CommRing S]

private lemma mapRingHom_C {R : Type*} [CommRing R] (φ : S →+* R) (u : S) :
    AddMonoidAlgebra.mapRingHom ℤ φ (C u) = C (φ u) := by
  ext n; rw [AddMonoidAlgebra.coeff_mapRingHom, C_apply, C_apply]; split_ifs <;> simp

private lemma mapRingHom_T {R : Type*} [CommRing R] (φ : S →+* R) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (T k : LaurentPolynomial S) = T k := by
  ext n; rw [AddMonoidAlgebra.coeff_mapRingHom, T_apply, T_apply]; split_ifs <;> simp

private lemma eval₂_id_invert_eq (u : Sˣ) (f : LaurentPolynomial S) :
    LaurentPolynomial.eval₂ (RingHom.id S) u⁻¹ (invert f) =
      LaurentPolynomial.eval₂ (RingHom.id S) u f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n r => simp [map_mul, invert_C, invert_T, zpow_neg]

/-- Guo--Zudilin creative-microscoping modulus `(T - u)(1 - u T)` in `LaurentPolynomial S`. -/
@[expose]
noncomputable def microscopeModulus (u : S) : LaurentPolynomial S :=
  (LaurentPolynomial.T 1 - LaurentPolynomial.C u) *
    (1 - LaurentPolynomial.C u * LaurentPolynomial.T 1)

/-- Definitional unfolding of `LaurentPolynomial.microscopeModulus`. -/
theorem microscopeModulus_def (u : S) :
    microscopeModulus u =
      (LaurentPolynomial.T 1 - LaurentPolynomial.C u) *
        (1 - LaurentPolynomial.C u * LaurentPolynomial.T 1) := rfl

@[simp, grind =]
theorem evalOne_microscopeModulus (u : S) :
    (microscopeModulus u).evalOne = (1 - u) ^ 2 := by
  rw [microscopeModulus_def, map_mul, map_sub, map_sub, map_one, map_mul,
    evalOne_T, evalOne_C, mul_one, sq]

/-- Coefficientwise ring homomorphisms commute with `LaurentPolynomial.microscopeModulus`. -/
theorem map_microscopeModulus {R : Type*} [CommRing R] (φ : S →+* R) (u : S) :
    AddMonoidAlgebra.mapRingHom ℤ φ (microscopeModulus u) = microscopeModulus (φ u) := by
  rw [microscopeModulus_def, microscopeModulus_def, map_mul, map_sub, map_sub, map_one, map_mul,
    mapRingHom_T, mapRingHom_C]

/-- Over any commutative ring `S`, divisibility by `microscopeModulus u` in `S[T;T⁻¹]` implies
divisibility of `f.evalOne` by `(1 - u) ^ 2` in `S`. -/
theorem one_sub_sq_dvd_evalOne_of_microscopeModulus_dvd {u : S} {f : LaurentPolynomial S}
    (h : microscopeModulus u ∣ f) : (1 - u) ^ 2 ∣ f.evalOne := by
  obtain ⟨g, rfl⟩ := h; rw [map_mul, evalOne_microscopeModulus]; exact dvd_mul_right _ _

/-- Symmetric paired $q$-Pochhammer product `(a x, x / a; base)_j` in `LaurentPolynomial S`,
representing `a` by `T 1` and `a⁻¹` by `T (-1)`. -/
@[expose]
noncomputable def pairedQPochhammer (x base : S) (j : ℕ) : LaurentPolynomial S :=
  TauCeti.qPochhammer (LaurentPolynomial.C x * LaurentPolynomial.T 1)
      (LaurentPolynomial.C base) j *
    TauCeti.qPochhammer (LaurentPolynomial.C x * LaurentPolynomial.T (-1))
      (LaurentPolynomial.C base) j

/-- Definitional unfolding of `LaurentPolynomial.pairedQPochhammer`. -/
theorem pairedQPochhammer_def (x base : S) (j : ℕ) :
    pairedQPochhammer x base j =
      TauCeti.qPochhammer (LaurentPolynomial.C x * LaurentPolynomial.T 1)
          (LaurentPolynomial.C base) j *
        TauCeti.qPochhammer (LaurentPolynomial.C x * LaurentPolynomial.T (-1))
          (LaurentPolynomial.C base) j := rfl

/-- At length `0`, `pairedQPochhammer x base 0 = 1`. -/
@[simp, grind =]
theorem pairedQPochhammer_zero (x base : S) : pairedQPochhammer x base 0 = 1 := by
  rw [pairedQPochhammer_def, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero, mul_one]

/-- Step recurrence for `LaurentPolynomial.pairedQPochhammer`. -/
theorem pairedQPochhammer_succ (x base : S) (j : ℕ) :
    pairedQPochhammer x base (j + 1) =
      pairedQPochhammer x base j *
        (1 - LaurentPolynomial.C (x * base ^ j) * LaurentPolynomial.T 1) *
        (1 - LaurentPolynomial.C (x * base ^ j) * LaurentPolynomial.T (-1)) := by
  rw [pairedQPochhammer_def, pairedQPochhammer_def, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_succ, ← map_pow,
    mul_right_comm (LaurentPolynomial.C x) (LaurentPolynomial.T 1),
    mul_right_comm (LaurentPolynomial.C x) (LaurentPolynomial.T (-1)), ← map_mul]
  ring

/-- `pairedQPochhammer x base j` is inversion-symmetric (`invert f = f`) in `S[T;T⁻¹]`. -/
theorem isSymmetric_pairedQPochhammer (x base : S) (j : ℕ) :
    (pairedQPochhammer x base j).IsSymmetric := by
  rw [isSymmetric_iff, pairedQPochhammer_def, map_mul]
  have h1 : invert (TauCeti.qPochhammer (C x * T 1) (C base) j) =
      TauCeti.qPochhammer (C x * T (-1)) (C base) j := by
    have h := TauCeti.map_qPochhammer invert.toRingHom (C x * T 1) (C base) j
    change invert _ = TauCeti.qPochhammer (invert (C x * T 1)) (invert (C base)) j at h
    rw [h, map_mul, invert_C, invert_T, invert_C]
  have h2 : invert (TauCeti.qPochhammer (C x * T (-1)) (C base) j) =
      TauCeti.qPochhammer (C x * T 1) (C base) j := by
    have h := TauCeti.map_qPochhammer invert.toRingHom (C x * T (-1)) (C base) j
    change invert _ = TauCeti.qPochhammer (invert (C x * T (-1))) (invert (C base)) j at h
    rw [h, map_mul, invert_C, invert_T, neg_neg, invert_C]
  rw [h1, h2, mul_comm]

/-- Evaluating `pairedQPochhammer x base j` via `eval₂ φ a` for any `φ : S →+* R` and unit `a : Rˣ`
gives `(φ x * a; φ base)_j * (φ x * a⁻¹; φ base)_j`. -/
theorem eval₂_pairedQPochhammer {R : Type*} [CommRing R] (φ : S →+* R) (a : Rˣ)
    (x base : S) (j : ℕ) :
    LaurentPolynomial.eval₂ φ a (pairedQPochhammer x base j) =
      TauCeti.qPochhammer (φ x * (a : R)) (φ base) j *
        TauCeti.qPochhammer (φ x * ((a⁻¹ : Rˣ) : R)) (φ base) j := by
  rw [pairedQPochhammer_def, map_mul, TauCeti.map_qPochhammer, TauCeti.map_qPochhammer]
  simp

/-- Evaluating `pairedQPochhammer x base j` at `T = 1` gives `TauCeti.qPochhammer x base j ^ 2`. -/
@[simp, grind =]
theorem evalOne_pairedQPochhammer (x base : S) (j : ℕ) :
    (pairedQPochhammer x base j).evalOne = TauCeti.qPochhammer x base j ^ 2 := by
  rw [evalOne_apply, eval₂_pairedQPochhammer, RingHom.id_apply, RingHom.id_apply,
    inv_one, Units.val_one, mul_one, sq]

/-- Coefficientwise ring homomorphisms commute with `LaurentPolynomial.pairedQPochhammer`. -/
theorem map_pairedQPochhammer {R : Type*} [CommRing R] (φ : S →+* R) (x base : S) (j : ℕ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (pairedQPochhammer x base j) =
      pairedQPochhammer (φ x) (φ base) j := by
  rw [pairedQPochhammer_def, pairedQPochhammer_def, map_mul,
    TauCeti.map_qPochhammer, TauCeti.map_qPochhammer, map_mul, map_mul,
    mapRingHom_C, mapRingHom_C, mapRingHom_T, mapRingHom_T]

end CommRing

section IsDomain

variable {S : Type*} [CommRing S] [IsDomain S]

/-- Exact root characterization of creative-microscoping divisibility over any integral domain `S`:
for a unit `u : Sˣ` with `u ≠ u⁻¹`, `microscopeModulus u` divides `f : LaurentPolynomial S` if and
only if `f` vanishes at both `u` and `u⁻¹`. -/
theorem microscopeModulus_dvd_iff {u : Sˣ} (hu : (u : S) ≠ ((u⁻¹ : Sˣ) : S))
    (f : LaurentPolynomial S) :
    microscopeModulus (u : S) ∣ f ↔
      LaurentPolynomial.eval₂ (RingHom.id S) u f = 0 ∧
        LaurentPolynomial.eval₂ (RingHom.id S) u⁻¹ f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨by simp [microscopeModulus_def], by simp [microscopeModulus_def, Units.mul_inv]⟩
  · rintro ⟨hu1, hu2⟩
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
    have hp_eval (v : Sˣ) (hv : LaurentPolynomial.eval₂ (RingHom.id S) v f = 0) :
        p.eval (v : S) = 0 := by
      have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id S) v) hp
      rw [eval₂_toLaurent, Polynomial.eval₂_id, map_mul, hv, zero_mul] at h1
      exact h1
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hp_eval u hu1)
    have hq_root : q.eval ((u⁻¹ : Sˣ) : S) = 0 := by
      have h0 : p.eval ((u⁻¹ : Sˣ) : S) = 0 := hp_eval u⁻¹ hu2
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hu.symm)
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
    have hLin : (T 1 - C ((u⁻¹ : Sˣ) : S) : LaurentPolynomial S) =
        (-C ((u⁻¹ : Sˣ) : S)) * (1 - C (u : S) * T 1) := by
      calc T 1 - C ((u⁻¹ : Sˣ) : S)
          = T 1 * C (((u⁻¹ : Sˣ) : S) * (u : S)) - C ((u⁻¹ : Sˣ) : S) := by
              rw [Units.inv_mul u, map_one, mul_one]
        _ = (-C ((u⁻¹ : Sˣ) : S)) * (1 - C (u : S) * T 1) := by rw [map_mul]; ring
    have hf_eq : f = microscopeModulus (u : S) *
        ((-C ((u⁻¹ : Sˣ) : S)) * r.toLaurent * T (-(n : ℤ))) := by
      have hpL := congrArg (fun g : LaurentPolynomial S ↦ g * T (-(n : ℤ))) hp
      simp only [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one] at hpL
      rw [← hpL, hq, hr]
      simp only [map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
      rw [hLin, microscopeModulus_def]
      ring
    exact ⟨_, hf_eq⟩

/-- Symmetric creative-microscoping descent: over an integral domain `S`, if `f : S[T;T⁻¹]` is
symmetric (`invert f = f`) and vanishes at a unit `u : Sˣ` with `u ≠ u⁻¹`, then
`microscopeModulus u ∣ f`. -/
theorem microscopeModulus_dvd_of_isSymmetric {u : Sˣ} (hu : (u : S) ≠ ((u⁻¹ : Sˣ) : S))
    {f : LaurentPolynomial S} (hsym : f.IsSymmetric)
    (hroot : LaurentPolynomial.eval₂ (RingHom.id S) u f = 0) :
    microscopeModulus (u : S) ∣ f := by
  refine (microscopeModulus_dvd_iff hu f).mpr ⟨hroot, ?_⟩
  rw [← hsym.invert_eq, eval₂_id_invert_eq, hroot]

end IsDomain

end LaurentPolynomial

/-! ### Cyclotomic Coprimality in `ℤ[X]` and $q \to 1$ Supercongruence Descent -/

namespace Polynomial

private lemma isRelPrime_of_irreducible_of_not_dvd {P Q : Polynomial ℤ}
    (hirr : Irreducible P) (hndvd : ¬ P ∣ Q) : IsRelPrime P Q := by
  intro d hdP hdQ
  obtain ⟨c, hc⟩ := hdP
  rcases hirr.isUnit_or_isUnit hc with hd | hcU
  · exact hd
  · obtain ⟨u, rfl⟩ := hcU
    have hPd : P ∣ d := ⟨(u⁻¹ : (Polynomial ℤ)ˣ), by simp [hc]⟩
    exact (hndvd (hPd.trans hdQ)).elim

/-- For every `n ≥ 1`, the cyclotomic polynomial `Φ_n(X)` is relatively prime to `X` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_X {n : ℕ} (hn : 1 ≤ n) :
    IsRelPrime (Polynomial.cyclotomic n ℤ) Polynomial.X := by
  refine isRelPrime_of_irreducible_of_not_dvd (Polynomial.cyclotomic.irreducible hn) fun hdvd ↦ ?_
  have hdvd_pow : Polynomial.cyclotomic n ℤ ∣ Polynomial.X ^ n :=
    hdvd.trans (dvd_pow_self Polynomial.X (by omega))
  have hdvd_one : Polynomial.cyclotomic n ℤ ∣ 1 := by
    simpa using dvd_sub hdvd_pow (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ)
  exact (Polynomial.cyclotomic.irreducible hn).not_isUnit (isUnit_of_dvd_one hdvd_one)

/-- For `n ≥ 1`, `k ≥ 1`, and `¬ n ∣ k`, `Φ_n(X)` is relatively prime to `1 - X ^ k` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_one_sub_X_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hndvd : ¬ n ∣ k) :
    IsRelPrime (Polynomial.cyclotomic n ℤ) (1 - Polynomial.X ^ k) := by
  refine isRelPrime_of_irreducible_of_not_dvd (Polynomial.cyclotomic.irreducible hn) fun hdvd ↦ ?_
  have hdvd_sub : Polynomial.cyclotomic n ℤ ∣ Polynomial.X ^ k - 1 := by
    simpa only [neg_sub] using dvd_neg.mpr hdvd
  have hdvd_rat : Polynomial.cyclotomic n ℚ ∣ Polynomial.X ^ k - 1 := by
    simpa [Polynomial.map_cyclotomic_int] using
      Polynomial.map_dvd (Int.castRingHom ℚ) hdvd_sub
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk ℚ] at hdvd_rat
  have hPrime : Prime (Polynomial.cyclotomic n ℚ) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.cyclotomic.irreducible_rat hn)
  obtain ⟨d, hd_mem, hd_dvd⟩ := Prime.exists_mem_finset_dvd hPrime hdvd_rat
  by_cases hnd : n = d
  · exact hndvd (hnd ▸ Nat.dvd_of_mem_divisors hd_mem)
  · exact hPrime.not_isUnit
      ((Polynomial.cyclotomic.isCoprime_rat hnd).isUnit_of_dvd' dvd_rfl hd_dvd)

/-- For every odd `n` and every `k : ℕ`, `Φ_n(X)` is relatively prime to `1 + X ^ k` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_one_add_X_pow {n : ℕ} (hn : Odd n) (k : ℕ) :
    IsRelPrime (Polynomial.cyclotomic n ℤ) (1 + Polynomial.X ^ k) := by
  have hn1 : 1 ≤ n := hn.pos
  by_cases hnk : n ∣ k
  · refine isRelPrime_of_irreducible_of_not_dvd
      (Polynomial.cyclotomic.irreducible hn1) fun hdvd ↦ ?_
    obtain ⟨m, rfl⟩ := hnk
    have hdvd_pow : Polynomial.cyclotomic n ℤ ∣ Polynomial.X ^ (n * m) - 1 :=
      (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ).trans <| by
        rw [pow_mul]; exact sub_one_dvd_pow_sub_one (Polynomial.X ^ n) m
    have hdvd_two : Polynomial.cyclotomic n ℤ ∣ (2 : Polynomial ℤ) := by
      have hsub := dvd_sub hdvd hdvd_pow
      rwa [show (1 + Polynomial.X ^ (n * m)) - (Polynomial.X ^ (n * m) - 1) =
        (2 : Polynomial ℤ) by ring] at hsub
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd_two (by norm_num)
    rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_ofNat] at hdeg
    have htot : 0 < n.totient := Nat.totient_pos.mpr hn1; omega
  · have hk0 : k ≠ 0 := fun h0 ↦ hnk (h0 ▸ dvd_zero n)
    have hndvd2 : ¬ n ∣ 2 * k := fun h2 ↦ hnk (hn.coprime_two_right.dvd_of_dvd_mul_left h2)
    have hrel := isRelPrime_cyclotomic_one_sub_X_pow hn1 (by omega) hndvd2
    rw [show (1 - Polynomial.X ^ (2 * k) : Polynomial ℤ) =
      (1 + Polynomial.X ^ k) * (1 - Polynomial.X ^ k) by ring] at hrel
    exact hrel.of_mul_right_left

/-- For odd `n = 2 * m + 1` and `j ≤ m`, `Φ_n(X)` is relatively prime to `(X²; X²)_j` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_qPochhammer_X_sq {m n j : ℕ} (hn : n = 2 * m + 1) (hj : j ≤ m) :
    IsRelPrime (Polynomial.cyclotomic n ℤ)
      (TauCeti.qPochhammer (Polynomial.X ^ 2) (Polynomial.X ^ 2) j) := by
  rw [TauCeti.qPochhammer_def]; refine IsRelPrime.prod_right fun i hi ↦ ?_
  have hi_lt : i < j := Finset.mem_range.mp hi
  rw [show (1 - Polynomial.X ^ 2 * (Polynomial.X ^ 2) ^ i : Polynomial ℤ) =
    1 - Polynomial.X ^ (2 * (i + 1)) by ring]
  refine isRelPrime_cyclotomic_one_sub_X_pow (by omega) (by omega) fun hdvd ↦ ?_
  have hle : n ≤ 2 * (i + 1) := Nat.le_of_dvd (by omega) hdvd; omega

/-- For odd `n` and any `j : ℕ`, `Φ_n(X)` is relatively prime to `(-X²; X²)_j` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_qPochhammer_neg_X_sq {n : ℕ} (hn : Odd n) (j : ℕ) :
    IsRelPrime (Polynomial.cyclotomic n ℤ)
      (TauCeti.qPochhammer (-Polynomial.X ^ 2) (Polynomial.X ^ 2) j) := by
  rw [TauCeti.qPochhammer_def]; refine IsRelPrime.prod_right fun i _ ↦ ?_
  rw [show (1 - -Polynomial.X ^ 2 * (Polynomial.X ^ 2) ^ i : Polynomial ℤ) =
    1 + Polynomial.X ^ (2 * (i + 1)) by ring]
  exact isRelPrime_cyclotomic_one_add_X_pow hn (2 * (i + 1))

/-- For odd `n` and any `j : ℕ`, `Φ_n(X)` is relatively prime to `(-X; X²)_j` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_qPochhammer_neg_X {n : ℕ} (hn : Odd n) (j : ℕ) :
    IsRelPrime (Polynomial.cyclotomic n ℤ)
      (TauCeti.qPochhammer (-Polynomial.X) (Polynomial.X ^ 2) j) := by
  rw [TauCeti.qPochhammer_def]; refine IsRelPrime.prod_right fun i _ ↦ ?_
  rw [show (1 - -Polynomial.X * (Polynomial.X ^ 2) ^ i : Polynomial ℤ) =
    1 + Polynomial.X ^ (2 * i + 1) by ring]
  exact isRelPrime_cyclotomic_one_add_X_pow hn (2 * i + 1)

/-- For odd `n = 2 * m + 1` and `j ≤ m`, `Φ_n(X)` is relatively prime to `(X; X²)_j` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_qPochhammer_X {m n j : ℕ} (hn : n = 2 * m + 1) (hj : j ≤ m) :
    IsRelPrime (Polynomial.cyclotomic n ℤ)
      (TauCeti.qPochhammer Polynomial.X (Polynomial.X ^ 2) j) := by
  rw [TauCeti.qPochhammer_def]; refine IsRelPrime.prod_right fun i hi ↦ ?_
  have hi_lt : i < j := Finset.mem_range.mp hi
  rw [show (1 - Polynomial.X * (Polynomial.X ^ 2) ^ i : Polynomial ℤ) =
    1 - Polynomial.X ^ (2 * i + 1) by ring]
  refine isRelPrime_cyclotomic_one_sub_X_pow (by omega) (by omega) fun hdvd ↦ ?_
  have hle : n ≤ 2 * i + 1 := Nat.le_of_dvd (by omega) hdvd; omega

/-- For odd `n = 2 * m + 1`, `1 ≤ k ≤ m + 1`, and `j ≤ m`, `Φ_n(X)` is relatively prime to
`(X^(2k); X²)_j` in `ℤ[X]`. -/
theorem isRelPrime_cyclotomic_qPochhammer_X_even_pow {m n k j : ℕ}
    (hn : n = 2 * m + 1) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (hj : j ≤ m) :
    IsRelPrime (Polynomial.cyclotomic n ℤ)
      (TauCeti.qPochhammer (Polynomial.X ^ (2 * k)) (Polynomial.X ^ 2) j) := by
  rw [TauCeti.qPochhammer_def]; refine IsRelPrime.prod_right fun i hi ↦ ?_
  have hi_lt : i < j := Finset.mem_range.mp hi
  rw [show (1 - Polynomial.X ^ (2 * k) * (Polynomial.X ^ 2) ^ i : Polynomial ℤ) =
    1 - Polynomial.X ^ (2 * (k + i)) by ring]
  have hOdd : Odd n := ⟨m, hn⟩
  refine isRelPrime_cyclotomic_one_sub_X_pow (by omega) (by omega) fun hdvd ↦ ?_
  have hle : n ≤ k + i := Nat.le_of_dvd (by omega)
    (hOdd.coprime_two_right.dvd_of_dvd_mul_left hdvd)
  omega

end Polynomial

namespace RatFunc

/-- Non-vacuity witness: the non-polynomial rational function `Φ₃(X)² / (1 + X²)` in `RatFunc ℚ`
vanishes modulo `Φ₃(X)²` over `ℤ[X]`. -/
theorem isModZeroInt_cyclotomic_three_sq_div_one_add_X_sq :
    RatFunc.IsModZeroInt (Polynomial.cyclotomic 3 ℤ ^ 2)
      (Polynomial.toRatFuncInt (Polynomial.cyclotomic 3 ℤ ^ 2) /
        Polynomial.toRatFuncInt (1 + Polynomial.X ^ 2)) := by
  have hne : (1 + Polynomial.X ^ 2 : Polynomial ℤ) ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval 0) h0; simp at hev
  exact ⟨Polynomial.cyclotomic 3 ℤ ^ 2, 1 + Polynomial.X ^ 2, hne, rfl, dvd_rfl,
    (Polynomial.isRelPrime_cyclotomic_one_add_X_pow ⟨1, rfl⟩ 2).pow_left⟩

/-- Creative-microscoping descent to `Φ_n(q)²`: if `F : (ℤ[q, q⁻¹])[a, a⁻¹]` is divisible by
`microscopeModulus (q^n)` and `D ∈ ℤ[q]` is nonzero and coprime to `Φ_n(q)`, then `F(1) / D(q)`
vanishes modulo `Φ_n(q)²` over `ℤ[q]`. -/
theorem isModZeroInt_cyclotomic_sq_of_microscope {n : ℕ} (hn : 1 ≤ n)
    {F : LaurentPolynomial (LaurentPolynomial ℤ)} {D : Polynomial ℤ}
    (hD0 : D ≠ 0) (hDcop : IsRelPrime (Polynomial.cyclotomic n ℤ) D)
    (hdvd : LaurentPolynomial.microscopeModulus (LaurentPolynomial.T (n : ℤ)) ∣ F) :
    RatFunc.IsModZeroInt (Polynomial.cyclotomic n ℤ ^ 2)
      (LaurentPolynomial.toRatFuncInt F.evalOne / Polynomial.toRatFuncInt D) := by
  obtain ⟨G, hG⟩ := LaurentPolynomial.one_sub_sq_dvd_evalOne_of_microscopeModulus_dvd hdvd
  obtain ⟨r, PG, hPG⟩ := LaurentPolynomial.exists_T_pow G
  set A₁ : Polynomial ℤ := (1 - Polynomial.X ^ n) ^ 2 * PG
  set A₂ : Polynomial ℤ := Polynomial.X ^ r * D
  have hA₂0 : A₂ ≠ 0 := mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hD0
  have hLaurentEq : F.evalOne * LaurentPolynomial.T (r : ℤ) = A₁.toLaurent := by
    rw [hG, mul_assoc, ← hPG]
    simp [A₁, map_mul, map_pow, map_sub]
  have hFracEq : LaurentPolynomial.toRatFuncInt F.evalOne / Polynomial.toRatFuncInt D =
      Polynomial.toRatFuncInt A₁ / Polynomial.toRatFuncInt A₂ := by
    have hRat := congrArg LaurentPolynomial.toRatFuncInt hLaurentEq
    rw [map_mul, LaurentPolynomial.toRatFuncInt_T, zpow_natCast,
      LaurentPolynomial.toRatFuncInt_toLaurent] at hRat
    have hXr0 : (RatFunc.X : RatFunc ℚ) ^ r ≠ 0 := pow_ne_zero r RatFunc.X_ne_zero
    have hA₂Rat : Polynomial.toRatFuncInt A₂ = RatFunc.X ^ r * Polynomial.toRatFuncInt D := by
      simp [A₂]
    rw [← hRat, hA₂Rat, mul_comm (RatFunc.X ^ r) (Polynomial.toRatFuncInt D),
      mul_div_mul_right _ _ hXr0]
  have hCycDvd : Polynomial.cyclotomic n ℤ ^ 2 ∣ A₁ := by
    have h1 : Polynomial.cyclotomic n ℤ ∣ 1 - Polynomial.X ^ n := by
      simpa only [neg_sub] using dvd_neg.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ)
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) PG
  have hCycCop : IsRelPrime (Polynomial.cyclotomic n ℤ ^ 2) A₂ :=
    ((Polynomial.isRelPrime_cyclotomic_X hn).pow_right.mul_right hDcop).pow_left
  exact ⟨A₁, A₂, hA₂0, hFracEq, hCycDvd, hCycCop⟩

/-- Two-sided congruence wrapper for `isModZeroInt_cyclotomic_sq_of_microscope` when
`A - B = F(1) / D(q)` in `RatFunc ℚ`. -/
theorem modEqInt_cyclotomic_sq_of_microscope {n : ℕ} (hn : 1 ≤ n)
    {F : LaurentPolynomial (LaurentPolynomial ℤ)} {D : Polynomial ℤ} {A B : RatFunc ℚ}
    (hD0 : D ≠ 0) (hDcop : IsRelPrime (Polynomial.cyclotomic n ℤ) D)
    (hdvd : LaurentPolynomial.microscopeModulus (LaurentPolynomial.T (n : ℤ)) ∣ F)
    (hAB : A - B = LaurentPolynomial.toRatFuncInt F.evalOne / Polynomial.toRatFuncInt D) :
    RatFunc.ModEqInt (Polynomial.cyclotomic n ℤ ^ 2) A B := by
  rw [modEqInt_iff, hAB]
  exact isModZeroInt_cyclotomic_sq_of_microscope hn hD0 hDcop hdvd

/-- Prime $q \to 1$ specialization: if `R ≡ S (mod Φ_p(q)²)` over `ℤ[q]` for a prime `p` and
`R - S = N(q) / D(q)` with `gcd(|D(1)|, p) = 1`, then `N(1) / D(1) ≡ 0 (mod p²)` in `ℚ`. -/
theorem qModEq_prime_sq_of_modEqInt_cyclotomic_sq {p : ℕ} (hp : p.Prime)
    {R S : RatFunc ℚ} (hcong : RatFunc.ModEqInt (Polynomial.cyclotomic p ℤ ^ 2) R S)
    {N D : Polynomial ℤ} (hD : (D.eval 1).natAbs.Coprime p)
    (hRS : R - S = Polynomial.toRatFuncInt N / Polynomial.toRatFuncInt D) :
    Rat.QModEq (p ^ 2) ((↑(N.eval 1) : ℚ) / (↑(D.eval 1) : ℚ)) 0 := by
  have hDeval0 : D.eval 1 ≠ 0 := fun h0 ↦
    hp.ne_one (by simpa [h0] using hD)
  have hD0 : D ≠ 0 := fun h0 ↦ hDeval0 (by simp [h0])
  obtain ⟨A₁, A₂, hA₂0, hEq, hDvdA₁, hCopA₂⟩ := hcong
  have hCrossRat : Polynomial.toRatFuncInt (N * A₂) = Polynomial.toRatFuncInt (A₁ * D) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (Polynomial.toRatFuncInt_ne_zero hD0)
      (Polynomial.toRatFuncInt_ne_zero hA₂0)).mp (hRS.symm.trans hEq)
  have hDvdN : Polynomial.cyclotomic p ℤ ^ 2 ∣ N :=
    hCopA₂.dvd_of_dvd_mul_right
      (Polynomial.toRatFuncInt_injective hCrossRat ▸ dvd_mul_of_dvd_left hDvdA₁ D)
  obtain ⟨K, hK⟩ := hDvdN
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hDvdEval : ((p ^ 2 : ℕ) : ℤ) ∣ N.eval 1 :=
    ⟨K.eval 1, by rw [hK, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one_cyclotomic_prime, Nat.cast_pow]⟩
  set d := D.eval 1
  have hb0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hDeval0
  have hbC : d.natAbs.Coprime (p ^ 2) := hD.pow_right 2
  have hSignSq : Int.sign d * Int.sign d = 1 := by
    rcases Int.sign_trichotomy d with hs | hs | hs
    · rw [hs]; rfl
    · exact (hDeval0 (Int.sign_eq_zero_iff_zero.mp hs)).elim
    · rw [hs]; rfl
  have hRatEq : (↑(N.eval 1) : ℚ) / (d : ℚ) - 0 =
      ((Int.sign d * N.eval 1 : ℤ) : ℚ) / (d.natAbs : ℚ) := by
    rw [sub_zero, div_eq_div_iff (Int.cast_ne_zero.mpr hDeval0) (Nat.cast_ne_zero.mpr hb0)]
    have hZ : N.eval 1 * (d.natAbs : ℤ) = Int.sign d * N.eval 1 * d := by
      calc N.eval 1 * (d.natAbs : ℤ)
          = (Int.sign d * Int.sign d) * N.eval 1 * (d.natAbs : ℤ) := by rw [hSignSq, one_mul]
        _ = Int.sign d * N.eval 1 * (Int.sign d * (d.natAbs : ℤ)) := by ring
        _ = Int.sign d * N.eval 1 * d := by rw [Int.sign_mul_natAbs]
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hZ
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hb0 hbC hRatEq
  exact Rat.qModEq_iff.mpr ⟨hPair.1, hPair.2 (dvd_mul_of_dvd_right hDvdEval (Int.sign d))⟩

/-- Two-sided prime $q \to 1$ specialization: if `R = N₁ / D₁` and `S = N₂ / D₂` are congruent
modulo `Φ_p(q)²` over `ℤ[q]` with `gcd(|D₁(1)|, p) = gcd(|D₂(1)|, p) = 1`, then
`N₁(1) / D₁(1) ≡ N₂(1) / D₂(1) (mod p²)` in `ℚ`. -/
theorem qModEq_prime_sq_of_modEqInt_cyclotomic_sq_eq_div {p : ℕ} (hp : p.Prime)
    {R S : RatFunc ℚ} {N₁ D₁ N₂ D₂ : Polynomial ℤ}
    (hcong : RatFunc.ModEqInt (Polynomial.cyclotomic p ℤ ^ 2) R S)
    (hR : R = Polynomial.toRatFuncInt N₁ / Polynomial.toRatFuncInt D₁)
    (hS : S = Polynomial.toRatFuncInt N₂ / Polynomial.toRatFuncInt D₂)
    (hD₁ : (D₁.eval 1).natAbs.Coprime p) (hD₂ : (D₂.eval 1).natAbs.Coprime p) :
    Rat.QModEq (p ^ 2) ((↑(N₁.eval 1) : ℚ) / (↑(D₁.eval 1) : ℚ))
      ((↑(N₂.eval 1) : ℚ) / (↑(D₂.eval 1) : ℚ)) := by
  have hD₁eval0 : D₁.eval 1 ≠ 0 := fun h0 ↦ hp.ne_one (by simpa [h0] using hD₁)
  have hD₂eval0 : D₂.eval 1 ≠ 0 := fun h0 ↦ hp.ne_one (by simpa [h0] using hD₂)
  have hD₁0 : D₁ ≠ 0 := fun h0 ↦ hD₁eval0 (by simp [h0])
  have hD₂0 : D₂ ≠ 0 := fun h0 ↦ hD₂eval0 (by simp [h0])
  have hDprod : ((D₁ * D₂).eval 1).natAbs.Coprime p := by
    rw [Polynomial.eval_mul, Int.natAbs_mul]; exact hD₁.mul_left hD₂
  have hRS : R - S =
      Polynomial.toRatFuncInt (N₁ * D₂ - N₂ * D₁) / Polynomial.toRatFuncInt (D₁ * D₂) := by
    rw [hR, hS, div_sub_div _ _ (Polynomial.toRatFuncInt_ne_zero hD₁0)
      (Polynomial.toRatFuncInt_ne_zero hD₂0), map_sub, map_mul, map_mul, map_mul]
    ring
  have hZero := qModEq_prime_sq_of_modEqInt_cyclotomic_sq hp hcong hDprod hRS
  have hEvalSub : (↑((N₁ * D₂ - N₂ * D₁).eval 1) : ℚ) / (↑((D₁ * D₂).eval 1) : ℚ) =
      (↑(N₁.eval 1) : ℚ) / (↑(D₁.eval 1) : ℚ) - (↑(N₂.eval 1) : ℚ) / (↑(D₂.eval 1) : ℚ) := by
    rw [div_sub_div _ _ (Int.cast_ne_zero.mpr hD₁eval0) (Int.cast_ne_zero.mpr hD₂eval0)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Int.cast_sub, Int.cast_mul]
    ring
  rw [hEvalSub, Rat.qModEq_iff, sub_zero] at hZero
  exact Rat.qModEq_iff.mpr hZero

/-- Hypothesis-sharpness counterexample for `qModEq_prime_sq_of_modEqInt_cyclotomic_sq`:
at `p = 3`, `Φ₃(q)² / (q + 2) ≡ 0 (mod Φ₃(q)²)` holds over `ℤ[q]`, yet evaluating numerator and
denominator at `q = 1` gives `9 / 3 = 3 ≢ 0 (mod 3²)` because `gcd(|1 + 2|, 3) ≠ 1`. -/
theorem not_qModEq_nine_cyclotomic_three_sq_div_X_add_two :
    RatFunc.ModEqInt (Polynomial.cyclotomic 3 ℤ ^ 2)
      (Polynomial.toRatFuncInt (Polynomial.cyclotomic 3 ℤ ^ 2) /
        Polynomial.toRatFuncInt (Polynomial.X + 2)) 0 ∧
    ¬ Rat.QModEq (3 ^ 2)
      ((↑((Polynomial.cyclotomic 3 ℤ ^ 2).eval 1) : ℚ) /
        (↑((Polynomial.X + 2 : Polynomial ℤ).eval 1) : ℚ)) 0 := by
  have hDenNe : (Polynomial.X + 2 : Polynomial ℤ) ≠ 0 := by
    intro h0; have hev := congrArg (Polynomial.eval 0) h0; simp at hev
  have hCop : IsRelPrime (Polynomial.cyclotomic 3 ℤ) (Polynomial.X + 2) := by
    refine Polynomial.isRelPrime_of_irreducible_of_not_dvd
      (Polynomial.cyclotomic.irreducible (by decide)) fun hdvd ↦ ?_
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hDenNe
    have hdegCyc : (Polynomial.cyclotomic 3 ℤ).natDegree = 2 := by
      rw [Polynomial.natDegree_cyclotomic]; decide
    have hdegLin : (Polynomial.X + 2 : Polynomial ℤ).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_add_C (2 : ℤ)
    omega
  refine ⟨⟨Polynomial.cyclotomic 3 ℤ ^ 2, Polynomial.X + 2, hDenNe, by rw [sub_zero],
    dvd_rfl, hCop.pow_left⟩, ?_⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Polynomial.eval_pow, Polynomial.eval_one_cyclotomic_prime]
  norm_num [Rat.qModEq_iff]

end RatFunc
