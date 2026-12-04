/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import PaperLib.Computability.Circuit.LinearThreshold
public import PaperLib.Computability.Circuit.MurogaThreshold

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThresholdWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Threshold Functions, Chow's Theorem, and Weight-from-Margin Bounds

This module extends `PaperLib.Computability.Circuit.LinearThreshold` from linear threshold gates
to degree-$d$ polynomial threshold gates and functions $f(x) = \mathrm{sgn}(p(x))$ on
$\{-1, +1\}^\iota$ (via `Matrix.bangSignVec`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.BooleanCircuit.bangSign`, `PaperLib.BooleanCircuit.bangMonomial`,
  `PaperLib.BooleanCircuit.bangPolyEval`, `PaperLib.BooleanCircuit.bangCoeff`: the $\{\pm 1\}$
  sign convention (`true ↦ 1`, `false ↦ -1`), multilinear sign monomials, and Fourier-Walsh
  expansions aligned with `Matrix.bangSignVec`.
- `PaperLib.BooleanCircuit.PolynomialThresholdGate`,
  `PaperLib.BooleanCircuit.PolynomialThresholdGate.poly`,
  `PaperLib.BooleanCircuit.PolynomialThresholdGate.eval`,
  `PaperLib.BooleanCircuit.PolynomialThresholdGate.Computes`,
  `PaperLib.BooleanCircuit.PolynomialThresholdGate.IsStrict`,
  `PaperLib.BooleanCircuit.PolynomialThresholdGate.HasMargin`,
  `PaperLib.BooleanCircuit.LinearThresholdGate.toPolynomialThresholdGate`,
  `PaperLib.BooleanCircuit.IsPolyThreshold`: degree-$d$ polynomial threshold gates, strictness and
  margin predicates, embedding of linear threshold gates, and degree-$d$ PTFs.

## Main results

- `PaperLib.BooleanCircuit.PolynomialThresholdGate.exists_strict_eq_eval`,
  `PaperLib.BooleanCircuit.LinearThresholdGate.exists_strict_eq_eval`,
  `PaperLib.BooleanCircuit.isPolyThreshold_iff_isPTF`,
  `PaperLib.BooleanCircuit.isPolyThreshold_one_iff_exists_linearThresholdGate`: strict threshold
  perturbation and equivalences with `Cslib.BitString.IsPTF` and `LinearThresholdGate`.
- `PaperLib.BooleanCircuit.eq_of_isPolyThreshold_of_fourierCoeff_eq_bounded`,
  `PaperLib.BooleanCircuit.eq_of_isPolyThreshold_of_bangCoeff_eq_bounded`,
  `PaperLib.BooleanCircuit.eq_of_linearThresholdGate_computes_of_fourierCoeff_eq_bounded`,
  `PaperLib.BooleanCircuit.eq_of_isPolyThreshold_of_fourierCoeff_eq`: Chow's uniqueness theorem
  among all bounded real functions $g : (\iota \to \mathrm{Bool}) \to [-1, 1]$.
- `PaperLib.BooleanCircuit.expect_abs_sub_le_of_margin`,
  `PaperLib.BooleanCircuit.expect_abs_sub_le_of_margin_linf`,
  `PaperLib.BooleanCircuit.expect_abs_sub_le_of_truncMargin`,
  `PaperLib.BooleanCircuit.expect_abs_sub_le_of_linearThresholdGate_muroga`: robust $L^1$ closeness
  under approximate Chow matching from margin, truncation, and Muroga's integer-weight bound.
- `PaperLib.BooleanCircuit.gotsman_linial_lowDegreeWeight_ge`,
  `PaperLib.BooleanCircuit.ltf_levelOneWeight_ge`,
  `PaperLib.BooleanCircuit.bruck_spectralL1_ge_one`,
  `PaperLib.BooleanCircuit.bruck_l2Weight_from_margin`,
  `PaperLib.BooleanCircuit.bruck_l1Weight_from_margin`,
  `PaperLib.BooleanCircuit.bruck_linfWeight_from_margin`,
  `PaperLib.BooleanCircuit.bruck_integer_weight_lower_bounds`: Gotsman–Linial and Bruck
  spectral and weight-from-margin lower bounds.

## References

- C. K. Chow, *On the characterization of threshold functions*, Proceedings of the 2nd Annual
  Symposium on Switching Circuit Theory and Logical Design (SWCT 1961), IEEE, 1961, pp. 34–38.
- J. Bruck, *Harmonic analysis of polynomial threshold functions*, SIAM J. Discrete Math. 3 (1990),
  no. 2, 168–177, `doi:10.1137/0403015`.
- C. Gotsman and N. Linial, *Spectral properties of threshold functions*, Combinatorica 14 (1994),
  no. 1, 35–50, `doi:10.1007/BF01305949`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapter 5,
  `ISBN 978-1-107-03832-5`.
-/

public section

namespace PaperLib.BooleanCircuit

open Cslib.BitString Finset
open scoped BigOperators

/-! ### Sign Convention, Multilinear Monomials, and Fourier Bridge -/

section SignAndMonomials

/-- Real sign of a Boolean bit in the `Matrix.bangSignVec` convention: `true ↦ 1` and
`false ↦ -1`. -/
def bangSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `PaperLib.BooleanCircuit.bangSign`. -/
lemma bangSign_def (b : Bool) : bangSign b = if b then 1 else -1 := by rfl

/-- `bangSign true = 1`. -/
@[simp, grind =] lemma bangSign_true : bangSign true = 1 := by rfl

/-- `bangSign false = -1`. -/
@[simp, grind =] lemma bangSign_false : bangSign false = -1 := by rfl

/-- Negating a bit negates `bangSign`. -/
@[simp, grind =] lemma bangSign_not (b : Bool) : bangSign (!b) = -bangSign b := by
  cases b <;> norm_num [bangSign]

/-- `bangSign` has absolute value `1`. -/
@[simp, grind =] lemma abs_bangSign (b : Bool) : |bangSign b| = 1 := by
  cases b <;> norm_num [bangSign]

/-- `bangSign b ^ 2 = 1`. -/
@[simp, grind =] lemma bangSign_sq (b : Bool) : bangSign b ^ 2 = 1 := by
  cases b <;> norm_num [bangSign]

/-- `bangSign b * bangSign b = 1`. -/
@[simp, grind =] lemma bangSign_mul_self (b : Bool) : bangSign b * bangSign b = 1 := by
  cases b <;> norm_num [bangSign]

/-- `bangSign b` equals `Cslib.BitString.signVal (!b)` and `-Cslib.BitString.signVal b`. -/
lemma bangSign_eq_signVal_not (b : Bool) : bangSign b = signVal (!b) := by
  cases b <;> norm_num [bangSign, signVal]

/-- `bangSign b` equals `-Cslib.BitString.signVal b`. -/
lemma bangSign_eq_neg_signVal (b : Bool) : bangSign b = -signVal b := by
  cases b <;> norm_num [bangSign, signVal]

/-- `Matrix.bangSignVec x i` in `ℝ` coincides with `bangSign (x i)`. -/
lemma bangSignVec_eq_bangSign {ι : Type*} (x : ι → Bool) (i : ι) :
    (Matrix.bangSignVec x i : ℝ) = bangSign (x i) := by rfl

/-- Multilinear sign monomial `∏ i ∈ S, Matrix.bangSignVec x i` on `ι → Bool`. -/
def bangMonomial {ι : Type*} (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, (Matrix.bangSignVec x i : ℝ)

/-- Definitional unfolding of `PaperLib.BooleanCircuit.bangMonomial`. -/
lemma bangMonomial_def {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    bangMonomial S x = ∏ i ∈ S, (Matrix.bangSignVec x i : ℝ) := by rfl

/-- The empty monomial is `1`. -/
@[simp, grind =] lemma bangMonomial_empty {ι : Type*} (x : ι → Bool) :
    bangMonomial (∅ : Finset ι) x = 1 := by rw [bangMonomial_def, prod_empty]

/-- The singleton monomial `{i}` evaluates to `(Matrix.bangSignVec x i : ℝ)`. -/
@[simp, grind =] lemma bangMonomial_singleton {ι : Type*} (i : ι) (x : ι → Bool) :
    bangMonomial {i} x = (Matrix.bangSignVec x i : ℝ) := by rw [bangMonomial_def, prod_singleton]

/-- `bangMonomial S x` equals the Walsh character `chi ℝ S` at negated coordinates `!x`. -/
lemma bangMonomial_eq_chi_not {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    bangMonomial S x = chi ℝ S (fun i ↦ !x i) := by
  simp only [bangMonomial_def, chi, bangSignVec_eq_bangSign, bangSign_eq_neg_signVal]
  refine prod_congr rfl fun i _ ↦ ?_
  cases x i <;> simp

/-- `bangMonomial S x` equals `(-1) ^ S.card * chi ℝ S x`. -/
lemma bangMonomial_eq_neg_one_pow_mul_chi {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    bangMonomial S x = (-1 : ℝ) ^ S.card * chi ℝ S x := by
  rw [bangMonomial_eq_chi_not]
  have h1 : ∀ i : ι, (-1 : ℝ) ^ (!x i).toNat = (-1 : ℝ) * (-1 : ℝ) ^ (x i).toNat := fun i ↦ by
    cases x i <;> simp
  simp only [chi, h1, prod_mul_distrib, prod_const]

/-- `bangMonomial S x` squares to `1`. -/
@[simp, grind =] lemma bangMonomial_mul_self {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    bangMonomial S x * bangMonomial S x = 1 := by
  rw [bangMonomial_eq_chi_not, chi_mul_self]

/-- `|bangMonomial S x| = 1`. -/
@[simp, grind =] lemma abs_bangMonomial {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    |bangMonomial S x| = 1 := by
  rw [bangMonomial_eq_chi_not, abs_chi]

/-- Evaluate a multilinear polynomial with coefficients `c : Finset ι → ℝ` in the `bangSignVec`
basis. -/
noncomputable def bangPolyEval {ι : Type*} [Fintype ι] (c : Finset ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ S : Finset ι, c S * bangMonomial S x

/-- Definitional unfolding of `PaperLib.BooleanCircuit.bangPolyEval`. -/
lemma bangPolyEval_def {ι : Type*} [Fintype ι] (c : Finset ι → ℝ) (x : ι → Bool) :
    bangPolyEval c x = ∑ S : Finset ι, c S * bangMonomial S x := by rfl

/-- Multilinear coefficient of `f : (ι → Bool) → ℝ` on `S` in the `bangSignVec` basis, defined as
`𝔼 x, f x * bangMonomial S x`. -/
noncomputable def bangCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  𝔼 x : ι → Bool, f x * bangMonomial S x

/-- Definitional unfolding of `PaperLib.BooleanCircuit.bangCoeff`. -/
lemma bangCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (S : Finset ι) :
    bangCoeff f S = 𝔼 x : ι → Bool, f x * bangMonomial S x := by rfl

/-- Relation between `bangCoeff` and `Cslib.BitString.fourierCoeff`:
`bangCoeff f S = (-1) ^ S.card * fourierCoeff f S`. -/
lemma bangCoeff_eq_neg_one_pow_mul_fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    bangCoeff f S = (-1 : ℝ) ^ S.card * fourierCoeff f S := by
  simp only [bangCoeff_def, bangMonomial_eq_neg_one_pow_mul_chi, fourierCoeff]
  simp_rw [mul_left_comm (f _), ← mul_expect]

/-- Relation between `fourierCoeff` and `bangCoeff`:
`fourierCoeff f S = (-1) ^ S.card * bangCoeff f S`. -/
lemma fourierCoeff_eq_neg_one_pow_mul_bangCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff f S = (-1 : ℝ) ^ S.card * bangCoeff f S := by
  rw [bangCoeff_eq_neg_one_pow_mul_fourierCoeff, ← mul_assoc, ← mul_pow]
  norm_num

/-- `|bangCoeff f S| = |fourierCoeff f S|`. -/
@[simp] lemma abs_bangCoeff_eq_abs_fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) : |bangCoeff f S| = |fourierCoeff f S| := by
  rw [bangCoeff_eq_neg_one_pow_mul_fourierCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]

/-- `bangCoeff f S ^ 2 = fourierCoeff f S ^ 2`. -/
@[simp] lemma bangCoeff_sq_eq_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) : bangCoeff f S ^ 2 = fourierCoeff f S ^ 2 := by
  rw [bangCoeff_eq_neg_one_pow_mul_fourierCoeff, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]
  norm_num

/-- Every function on `ι → Bool` equals its `bangMonomial` expansion. -/
theorem sum_bangCoeff_mul_bangMonomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S : Finset ι, bangCoeff f S * bangMonomial S x = f x := by
  have hterm : ∀ S : Finset ι, bangCoeff f S * bangMonomial S x = fourierCoeff f S * chi ℝ S x := by
    intro S
    rw [bangCoeff_eq_neg_one_pow_mul_fourierCoeff, bangMonomial_eq_neg_one_pow_mul_chi]
    calc
      ((-1 : ℝ) ^ S.card * fourierCoeff f S) * ((-1 : ℝ) ^ S.card * chi ℝ S x)
          = ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) * (fourierCoeff f S * chi ℝ S x) := by ring
      _ = fourierCoeff f S * chi ℝ S x := by
          rw [← mul_pow]; norm_num
  simp_rw [hterm, sum_fourierCoeff_mul_chi]

/-- `bangCoeff` recovers the coefficients `c` of `bangPolyEval c`. -/
theorem bangCoeff_bangPolyEval {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Finset ι → ℝ)
    (S : Finset ι) : bangCoeff (bangPolyEval c) S = c S := by
  have hpoly : bangPolyEval c =
      fun x ↦ ∑ T : Finset ι, ((-1 : ℝ) ^ T.card * c T) * chi ℝ T x := by
    funext x
    simp only [bangPolyEval_def, bangMonomial_eq_neg_one_pow_mul_chi]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring
  rw [bangCoeff_eq_neg_one_pow_mul_fourierCoeff, hpoly, fourierCoeff_sum_mul_chi, ← mul_assoc,
    ← mul_pow]
  norm_num

/-- Plancherel's identity in the `bangSignVec` basis. -/
theorem expect_mul_eq_sum_bangCoeff_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ) :
    𝔼 x : ι → Bool, f x * g x = ∑ S : Finset ι, bangCoeff f S * bangCoeff g S := by
  rw [expect_mul_eq_sum_fourierCoeff_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bangCoeff_eq_neg_one_pow_mul_fourierCoeff, bangCoeff_eq_neg_one_pow_mul_fourierCoeff]
  have h1 : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by rw [← mul_pow]; norm_num
  calc
    fourierCoeff f S * fourierCoeff g S
        = ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) * (fourierCoeff f S * fourierCoeff g S) := by
            rw [h1, one_mul]
    _ = ((-1 : ℝ) ^ S.card * fourierCoeff f S) * ((-1 : ℝ) ^ S.card * fourierCoeff g S) := by
            ring

/-- Parseval's identity in the `bangSignVec` basis. -/
theorem expect_sq_eq_sum_bangCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    𝔼 x : ι → Bool, f x ^ 2 = ∑ S : Finset ι, bangCoeff f S ^ 2 := by
  simpa only [sq] using expect_mul_eq_sum_bangCoeff_mul f f

end SignAndMonomials

/-! ### Polynomial Threshold Gates and Degree-$d$ PTFs -/

section GatesAndPTF

/-- A degree-$d$ real-weighted polynomial threshold gate on `ι → Bool` in the `Matrix.bangSignVec`
basis, specified by multilinear coefficients `coeffs`, degree bound `degree`, and `threshold`. -/
@[ext]
structure PolynomialThresholdGate (ι : Type*) where
  /-- Real weight attached to each subset monomial `S : Finset ι`. -/
  coeffs : Finset ι → ℝ
  /-- Degree bound restricting active monomials to `S.card ≤ degree`. -/
  degree : ℕ
  /-- Activation threshold compared against the multilinear polynomial sum. -/
  threshold : ℝ

namespace PolynomialThresholdGate

variable {ι : Type*}

/-- Multilinear polynomial `∑_{|S| ≤ g.degree} g.coeffs S * bangMonomial S x` associated with
`g`. -/
noncomputable def poly [Fintype ι] (g : PolynomialThresholdGate ι) (x : ι → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ g.degree),
    g.coeffs S * bangMonomial S x

/-- Definitional unfolding of `PolynomialThresholdGate.poly`. -/
lemma poly_def [Fintype ι] (g : PolynomialThresholdGate ι) (x : ι → Bool) :
    g.poly x = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ g.degree),
      g.coeffs S * bangMonomial S x := by rfl

/-- `g.poly` vanishes on Fourier coefficients of cardinality strictly greater than `g.degree`. -/
lemma fourierCoeff_poly_eq_zero_of_lt [Fintype ι] [DecidableEq ι]
    (g : PolynomialThresholdGate ι) {S : Finset ι} (hS : g.degree < S.card) :
    fourierCoeff g.poly S = 0 := by
  have hpoly : g.poly =
      bangPolyEval (fun T : Finset ι ↦ if T.card ≤ g.degree then g.coeffs T else 0) := by
    funext x
    simp only [poly_def, bangPolyEval_def, sum_filter, ite_mul, zero_mul]
  rw [fourierCoeff_eq_neg_one_pow_mul_bangCoeff, hpoly, bangCoeff_bangPolyEval]
  simp [not_le.mpr hS]

/-- Evaluate a polynomial threshold gate `g` at `x : ι → Bool`. -/
noncomputable def eval [Fintype ι] (g : PolynomialThresholdGate ι) (x : ι → Bool) : Bool :=
  decide (g.threshold ≤ g.poly x)

/-- Pointwise evaluation formula for `PolynomialThresholdGate.eval`. -/
lemma eval_apply [Fintype ι] (g : PolynomialThresholdGate ι) (x : ι → Bool) :
    g.eval x = decide (g.threshold ≤ g.poly x) := by rfl

/-- `g.eval x = true ↔ g.threshold ≤ g.poly x`. -/
@[simp, grind =] lemma eval_eq_true_iff [Fintype ι] (g : PolynomialThresholdGate ι)
    (x : ι → Bool) : g.eval x = true ↔ g.threshold ≤ g.poly x := by
  simp [eval]

/-- `g.eval x = false ↔ g.poly x < g.threshold`. -/
@[simp, grind =] lemma eval_eq_false_iff [Fintype ι] (g : PolynomialThresholdGate ι)
    (x : ι → Bool) : g.eval x = false ↔ g.poly x < g.threshold := by
  simp [eval]

/-- A polynomial threshold gate `g` computes `f : (ι → Bool) → Bool` if `g.eval x = f x`
everywhere. -/
def Computes [Fintype ι] (g : PolynomialThresholdGate ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x : ι → Bool, g.eval x = f x

/-- Definitional characterization of `PolynomialThresholdGate.Computes`. -/
@[grind =] lemma computes_iff [Fintype ι] (g : PolynomialThresholdGate ι)
    (f : (ι → Bool) → Bool) : g.Computes f ↔ ∀ x : ι → Bool, g.eval x = f x := by exact Iff.rfl

/-- A polynomial threshold gate `g` is strict if its polynomial never equals `g.threshold`. -/
def IsStrict [Fintype ι] (g : PolynomialThresholdGate ι) : Prop :=
  ∀ x : ι → Bool, g.poly x ≠ g.threshold

/-- Definitional characterization of `PolynomialThresholdGate.IsStrict`. -/
lemma isStrict_iff [Fintype ι] (g : PolynomialThresholdGate ι) :
    g.IsStrict ↔ ∀ x : ι → Bool, g.poly x ≠ g.threshold := by exact Iff.rfl

/-- A polynomial threshold gate `g` has margin `γ` if `γ ≤ |g.poly x - g.threshold|` for all
`x`. -/
def HasMargin [Fintype ι] (g : PolynomialThresholdGate ι) (γ : ℝ) : Prop :=
  ∀ x : ι → Bool, γ ≤ |g.poly x - g.threshold|

/-- Definitional characterization of `PolynomialThresholdGate.HasMargin`. -/
lemma hasMargin_iff [Fintype ι] (g : PolynomialThresholdGate ι) (γ : ℝ) :
    g.HasMargin γ ↔ ∀ x : ι → Bool, γ ≤ |g.poly x - g.threshold| := by exact Iff.rfl

/-- If `g.Computes f`, then `0 ≤ bangSign (f x) * (g.poly x - g.threshold)` everywhere. -/
lemma zero_le_bangSign_mul_sub [Fintype ι] {g : PolynomialThresholdGate ι}
    {f : (ι → Bool) → Bool} (hf : g.Computes f) (x : ι → Bool) :
    0 ≤ bangSign (f x) * (g.poly x - g.threshold) := by
  have hx := hf x
  cases hfx : f x
  · rw [hfx] at hx
    have hlt : g.poly x < g.threshold := (eval_eq_false_iff g x).mp hx
    rw [bangSign_false]
    linarith
  · rw [hfx] at hx
    have hle : g.threshold ≤ g.poly x := (eval_eq_true_iff g x).mp hx
    rw [bangSign_true]
    linarith

/-- If `g` is strict and computes `f`, then `0 < bangSign (f x) * (g.poly x - g.threshold)`
everywhere. -/
lemma pos_bangSign_mul_sub_of_isStrict [Fintype ι] {g : PolynomialThresholdGate ι}
    {f : (ι → Bool) → Bool} (hf : g.Computes f) (hs : g.IsStrict) (x : ι → Bool) :
    0 < bangSign (f x) * (g.poly x - g.threshold) := by
  have hne : g.poly x - g.threshold ≠ 0 := sub_ne_zero.mpr (hs x)
  have hnn := zero_le_bangSign_mul_sub hf x
  have hmul_ne : bangSign (f x) * (g.poly x - g.threshold) ≠ 0 := by
    refine mul_ne_zero ?_ hne
    cases f x <;> norm_num [bangSign]
  exact lt_of_le_of_ne hnn hmul_ne.symm

/-- Every `PolynomialThresholdGate` on a finite domain admits a strict perturbation with a strictly
smaller threshold and the exact same Boolean evaluation function. -/
theorem exists_strict_eq_eval [Fintype ι] (g : PolynomialThresholdGate ι) :
    ∃ g' : PolynomialThresholdGate ι,
      g'.coeffs = g.coeffs ∧ g'.degree = g.degree ∧ g'.threshold < g.threshold ∧ g'.IsStrict ∧
        ∀ x : ι → Bool, g'.eval x = g.eval x := by
  classical
  let below : Finset (ι → Bool) := Finset.univ.filter (fun x ↦ g.poly x < g.threshold)
  let θ' : ℝ :=
    if h : below.Nonempty then (below.sup' h g.poly + g.threshold) / 2 else g.threshold - 1
  have hθ'_lt : θ' < g.threshold := by
    dsimp [θ']
    split_ifs with h
    · have hsup : below.sup' h g.poly < g.threshold := by
        rw [Finset.sup'_lt_iff]
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      linarith
    · linarith
  have hbelow_lt : ∀ x : ι → Bool, g.poly x < g.threshold → g.poly x < θ' := by
    intro x hx
    have hmem : x ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hne : below.Nonempty := ⟨x, hmem⟩
    have hle : g.poly x ≤ below.sup' hne g.poly := Finset.le_sup' g.poly hmem
    dsimp [θ']
    simp only [hne, ↓reduceDIte]
    linarith
  refine ⟨{ coeffs := g.coeffs, degree := g.degree, threshold := θ' }, rfl, rfl, hθ'_lt, ?_, ?_⟩
  · intro x hxeq
    change g.poly x = θ' at hxeq
    by_cases hlt : g.poly x < g.threshold
    · exact absurd hxeq (ne_of_lt (hbelow_lt x hlt))
    · have hge : g.threshold ≤ g.poly x := not_lt.mp hlt
      linarith
  · intro x
    change decide (θ' ≤ g.poly x) = decide (g.threshold ≤ g.poly x)
    by_cases hlt : g.poly x < g.threshold
    · have hlt' := hbelow_lt x hlt
      simp [not_le.mpr hlt, not_le.mpr hlt']
    · have hge : g.threshold ≤ g.poly x := not_lt.mp hlt
      have hge' : θ' ≤ g.poly x := le_of_lt (lt_of_lt_of_le hθ'_lt hge)
      simp [hge, hge']

end PolynomialThresholdGate

/-- Embed a `LinearThresholdGate` into a degree-`1` `PolynomialThresholdGate`. -/
noncomputable def LinearThresholdGate.toPolynomialThresholdGate {ι : Type*}
    (g : LinearThresholdGate ι) : PolynomialThresholdGate ι where
  coeffs S := by
    classical
    exact if h : ∃ j : ι, S = {j} then g.weights h.choose else 0
  degree := 1
  threshold := g.threshold

/-- The embedded `PolynomialThresholdGate` has degree `1`. -/
@[simp] lemma LinearThresholdGate.toPolynomialThresholdGate_degree {ι : Type*}
    (g : LinearThresholdGate ι) : g.toPolynomialThresholdGate.degree = 1 := by rfl

/-- The embedded `PolynomialThresholdGate` has the same threshold as `g`. -/
@[simp] lemma LinearThresholdGate.toPolynomialThresholdGate_threshold {ι : Type*}
    (g : LinearThresholdGate ι) : g.toPolynomialThresholdGate.threshold = g.threshold := by rfl

/-- The polynomial of `g.toPolynomialThresholdGate` equals `∑ j, g.weights j * bangSignVec x j`. -/
lemma LinearThresholdGate.toPolynomialThresholdGate_poly {ι : Type*} [Fintype ι]
    (g : LinearThresholdGate ι) (x : ι → Bool) :
    g.toPolynomialThresholdGate.poly x =
      ∑ j : ι, g.weights j * (Matrix.bangSignVec x j : ℝ) := by
  classical
  let filt := Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1)
  have hdecomp : filt =
      insert (∅ : Finset ι) (Finset.univ.image (fun j : ι ↦ ({j} : Finset ι))) := by
    ext S
    simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hS
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
        exact Or.inr ⟨a, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · simp
      · simp
  rw [PolynomialThresholdGate.poly_def, LinearThresholdGate.toPolynomialThresholdGate_degree,
    show Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1) = filt from rfl, hdecomp]
  have hnot : (∅ : Finset ι) ∉ Finset.univ.image (fun j : ι ↦ ({j} : Finset ι)) := by
    simp
  rw [Finset.sum_insert hnot, Finset.sum_image]
  · have h0 : g.toPolynomialThresholdGate.coeffs ∅ = 0 := by
      simp [LinearThresholdGate.toPolynomialThresholdGate]
    rw [h0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : g.toPolynomialThresholdGate.coeffs {j} = g.weights j := by
      have hex : ∃ k : ι, ({j} : Finset ι) = {k} := ⟨j, rfl⟩
      simp only [LinearThresholdGate.toPolynomialThresholdGate, hex, ↓reduceDIte]
      have hch : hex.choose = j := Finset.singleton_injective hex.choose_spec.symm
      rw [hch]
    rw [hcoeff, bangMonomial_singleton]
  · intro a _ b _ hab
    exact Finset.singleton_injective hab

/-- `g.toPolynomialThresholdGate.eval x = g.eval x` for all `x`. -/
@[simp] lemma LinearThresholdGate.toPolynomialThresholdGate_eval {ι : Type*} [Fintype ι]
    (g : LinearThresholdGate ι) (x : ι → Bool) :
    g.toPolynomialThresholdGate.eval x = g.eval x := by
  rw [PolynomialThresholdGate.eval_apply, g.toPolynomialThresholdGate_poly,
    g.toPolynomialThresholdGate_threshold, LinearThresholdGate.eval_apply]

/-- Every `LinearThresholdGate` on a finite domain admits a strict perturbation with a strictly
smaller threshold and the same evaluation. -/
theorem LinearThresholdGate.exists_strict_eq_eval {ι : Type*} [Fintype ι]
    (g : LinearThresholdGate ι) :
    ∃ g' : LinearThresholdGate ι,
      g'.weights = g.weights ∧ g'.threshold < g.threshold ∧
      (∀ x : ι → Bool, ∑ j : ι, g'.weights j * (Matrix.bangSignVec x j : ℝ) ≠ g'.threshold) ∧
      ∀ x : ι → Bool, g'.eval x = g.eval x := by
  obtain ⟨pg, _, _, hlt, hstr, hev⟩ := g.toPolynomialThresholdGate.exists_strict_eq_eval
  have hpoly : ∀ x, pg.poly x = ∑ j : ι, g.weights j * (Matrix.bangSignVec x j : ℝ) := by
    intro x
    have hpg : pg.poly x = g.toPolynomialThresholdGate.poly x := by
      simp [PolynomialThresholdGate.poly_def, ‹pg.coeffs = g.toPolynomialThresholdGate.coeffs›,
        ‹pg.degree = g.toPolynomialThresholdGate.degree›]
    rw [hpg, g.toPolynomialThresholdGate_poly]
  refine ⟨{ weights := g.weights, threshold := pg.threshold }, rfl, hlt, ?_, ?_⟩
  · intro x
    simpa only [hpoly x] using hstr x
  · intro x
    rw [LinearThresholdGate.eval_apply, ← hpoly x, ← PolynomialThresholdGate.eval_apply, hev x,
      g.toPolynomialThresholdGate_eval]

/-- A Boolean function `f : (ι → Bool) → Bool` is a degree-`d` polynomial threshold function if it
is computed by a `PolynomialThresholdGate` of degree at most `d`. -/
def IsPolyThreshold {ι : Type*} [Fintype ι] (d : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ g : PolynomialThresholdGate ι, g.degree ≤ d ∧ g.Computes f

/-- Definitional unfolding of `PaperLib.BooleanCircuit.IsPolyThreshold`. -/
lemma isPolyThreshold_def {ι : Type*} [Fintype ι] (d : ℕ) (f : (ι → Bool) → Bool) :
    IsPolyThreshold d f = ∃ g : PolynomialThresholdGate ι, g.degree ≤ d ∧ g.Computes f := by rfl

/-- Monotonicity of `IsPolyThreshold` in the degree bound. -/
lemma IsPolyThreshold.mono {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {f : (ι → Bool) → Bool} (hf : IsPolyThreshold d₁ f) : IsPolyThreshold d₂ f := by
  rcases hf with ⟨g, hgd, hgc⟩
  exact ⟨g, hgd.trans hd, hgc⟩

/-- Equivalence between `IsPolyThreshold d f` and `Cslib.BitString.IsPTF d f`. -/
theorem isPolyThreshold_iff_isPTF {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (f : (ι → Bool) → Bool) : IsPolyThreshold d f ↔ IsPTF d f := by
  rw [isPTF_iff]
  constructor
  · rintro ⟨g, hgd, hgc⟩
    obtain ⟨g', hc', hd', _, hs', hev'⟩ := g.exists_strict_eq_eval
    have hcomp' : g'.Computes f := fun x ↦ (hev' x).trans (hgc x)
    refine ⟨fun x ↦ -(g'.poly x - g'.threshold), ?_, ?_⟩
    · intro S hS
      have hdeg : g'.degree < S.card := lt_of_le_of_lt (hd'.le.trans hgd) hS
      have hsub : (fun x ↦ -(g'.poly x - g'.threshold)) =
          fun x ↦ (-1 : ℝ) * g'.poly x + g'.threshold := by funext x; ring
      rw [hsub, fourierCoeff_add, fourierCoeff_const_mul,
        g'.fourierCoeff_poly_eq_zero_of_lt hdeg, mul_zero, zero_add, fourierCoeff_const]
      have hne : S ≠ ∅ := by
        intro hE
        rw [hE, card_empty] at hS
        exact Nat.not_lt_zero _ hS
      simp [hne]
    · intro x
      have hpos := g'.pos_bangSign_mul_sub_of_isStrict hcomp' hs' x
      rwa [bangSign_eq_neg_signVal, neg_mul, ← mul_neg] at hpos
  · rintro ⟨p, hpdeg, hpos⟩
    let pg : PolynomialThresholdGate ι :=
      { coeffs := fun S ↦ -(bangCoeff p S), degree := d, threshold := 0 }
    refine ⟨pg, le_rfl, ?_⟩
    intro x
    rw [PolynomialThresholdGate.eval_apply]
    have hpoly : pg.poly x = -p x := by
      rw [PolynomialThresholdGate.poly_def]
      have hsplit : ∑ S : Finset ι, bangCoeff p S * bangMonomial S x =
          ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
            bangCoeff p S * bangMonomial S x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
        have hlt : d < S.card := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hSn
        rw [bangCoeff_eq_neg_one_pow_mul_fourierCoeff, hpdeg S hlt, mul_zero, zero_mul]
      rw [← sum_bangCoeff_mul_bangMonomial p x, hsplit, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ by
        simp only [pg]
        ring
    change decide (0 ≤ pg.poly x) = f x
    rw [hpoly]
    have hx := hpos x
    cases hfx : f x <;> simp only [hfx, signVal_false, signVal_true, one_mul, neg_one_mul] at hx ⊢
    · simp only [decide_eq_false_iff_not, not_le]
      linarith
    · simp only [decide_eq_true_eq]
      linarith

/-- A Boolean function is degree-`1` PTF if and only if it is computed by a `LinearThresholdGate`.
-/
theorem isPolyThreshold_one_iff_exists_linearThresholdGate {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) :
    IsPolyThreshold 1 f ↔ ∃ g : LinearThresholdGate ι, g.Computes f := by
  classical
  constructor
  · rintro ⟨pg, hdeg, hcomp⟩
    let w : ι → ℝ := fun j ↦ if ({j} : Finset ι).card ≤ pg.degree then pg.coeffs {j} else 0
    let c0 : ℝ := if (∅ : Finset ι).card ≤ pg.degree then pg.coeffs ∅ else 0
    refine ⟨{ weights := w, threshold := pg.threshold - c0 },
      (LinearThresholdGate.computes_iff _ _).mpr fun x ↦ ?_⟩
    rw [LinearThresholdGate.eval_apply, ← hcomp x, PolynomialThresholdGate.eval_apply]
    have hpoly : pg.poly x = c0 + ∑ j : ι, w j * (Matrix.bangSignVec x j : ℝ) := by
      let filt := Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ pg.degree)
      have hsub : filt ⊆
          insert (∅ : Finset ι) (Finset.univ.image (fun j : ι ↦ ({j} : Finset ι))) := by
        intro S hS
        have hS1 : S.card ≤ 1 := (Finset.mem_filter.mp hS).2.trans hdeg
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with h0 | h1
        · rw [Finset.card_eq_zero.mp h0]
          exact Finset.mem_insert_self _ _
        · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      rw [PolynomialThresholdGate.poly_def, show Finset.univ.filter (fun S : Finset ι ↦
          S.card ≤ pg.degree) = filt from rfl]
      have hconv : ∑ S ∈ filt, pg.coeffs S * bangMonomial S x =
          ∑ S ∈ insert (∅ : Finset ι) (Finset.univ.image (fun j : ι ↦ ({j} : Finset ι))),
            if S ∈ filt then pg.coeffs S * bangMonomial S x else 0 := by
        rw [← Finset.sum_sdiff hsub]
        have hrem : ∑ S ∈ (insert (∅ : Finset ι) (Finset.univ.image
            (fun j : ι ↦ ({j} : Finset ι)))) \ filt,
            (if S ∈ filt then pg.coeffs S * bangMonomial S x else 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          simp [(Finset.mem_sdiff.mp hS).2]
        rw [hrem, zero_add]
        refine Finset.sum_congr rfl fun S hS ↦ by simp [hS]
      rw [hconv, Finset.sum_insert (by simp), Finset.sum_image]
      · congr 1
        · by_cases h0 : (∅ : Finset ι).card ≤ pg.degree
          · simp [filt, c0]
          · simp [filt, c0]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : ({j} : Finset ι).card ≤ pg.degree
          · simp [filt, w]
          · simp [filt, w]
      · intro a _ b _ hab; exact Finset.singleton_injective hab
    rw [hpoly]
    congr 1
    exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rintro ⟨g, hcomp⟩
    exact ⟨g.toPolynomialThresholdGate, le_rfl, fun x ↦ (g.toPolynomialThresholdGate_eval x).trans
      ((LinearThresholdGate.computes_iff _ _).mp hcomp x)⟩

end GatesAndPTF

/-! ### Chow's Uniqueness Theorem Among Bounded Real Functions -/

section ChowUniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Chow's Uniqueness Theorem (Bounded-Function Form)** [Chow 1961; O'Donnell Ch. 5]:
any degree-`d` polynomial threshold function `f`, encoded as `x ↦ bangSign (f x)` in `{-1, +1}`,
is uniquely determined among all bounded functions `g : (ι → Bool) → [-1, 1]` by its degree-`≤ d`
Walsh–Fourier coefficients. -/
theorem eq_of_isPolyThreshold_of_fourierCoeff_eq_bounded {d : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsPolyThreshold d f) {g : (ι → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hfc : ∀ S : Finset ι, S.card ≤ d →
      fourierCoeff g S = fourierCoeff (fun y ↦ bangSign (f y)) S) :
    ∀ x : ι → Bool, g x = bangSign (f x) := by
  rcases hf with ⟨pg, hgd, hgc⟩
  obtain ⟨pg', _, hgd', _, hs', hev'⟩ := pg.exists_strict_eq_eval
  have hcomp : pg'.Computes f := fun x ↦ (hev' x).trans (hgc x)
  let p : (ι → Bool) → ℝ := fun x ↦ pg'.poly x - pg'.threshold
  have hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0 := by
    intro S hS
    have hlt : pg'.degree < S.card := lt_of_le_of_lt (hgd'.le.trans hgd) hS
    have hne : S ≠ ∅ := by
      intro hE
      rw [hE, card_empty] at hS
      exact Nat.not_lt_zero _ hS
    simp [p, fourierCoeff_sub, pg'.fourierCoeff_poly_eq_zero_of_lt hlt, fourierCoeff_const, hne]
  have hpos : ∀ x, 0 < bangSign (f x) * p x := pg'.pos_bangSign_mul_sub_of_isStrict hcomp hs'
  have hexp_zero : 𝔼 x : ι → Bool, (bangSign (f x) - g x) * p x = 0 := by
    rw [expect_mul_eq_sum_fourierCoeff_mul]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hS : S.card ≤ d
    · rw [fourierCoeff_sub, hfc S hS, sub_self, zero_mul]
    · rw [hpdeg S (not_le.mp hS), mul_zero]
  have hnn : ∀ x : ι → Bool, 0 ≤ (bangSign (f x) - g x) * p x := by
    intro x
    have hmul : (bangSign (f x) - g x) * p x =
        (1 - bangSign (f x) * g x) * (bangSign (f x) * p x) := by
      calc
        (bangSign (f x) - g x) * p x
            = bangSign (f x) * p x - g x * p x := by ring
        _ = bangSign (f x) * p x - (bangSign (f x) * bangSign (f x)) * g x * p x := by
            rw [bangSign_mul_self, one_mul]
        _ = (1 - bangSign (f x) * g x) * (bangSign (f x) * p x) := by ring
    rw [hmul]
    refine mul_nonneg ?_ (le_of_lt (hpos x))
    have hle1 : bangSign (f x) * g x ≤ 1 := by
      calc
        bangSign (f x) * g x ≤ |bangSign (f x) * g x| := le_abs_self _
        _ = |bangSign (f x)| * |g x| := abs_mul _ _
        _ = |g x| := by rw [abs_bangSign, one_mul]
        _ ≤ 1 := hg x
    linarith
  have hsum_zero : ∑ x : ι → Bool, (bangSign (f x) - g x) * p x = 0 := by
    rw [Fintype.expect_eq_sum_div_card] at hexp_zero
    have hpos_card : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by positivity
    exact (div_eq_zero_iff.mp hexp_zero).resolve_right hpos_card.ne'
  have hall : ∀ x : ι → Bool, (bangSign (f x) - g x) * p x = 0 := by
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp hsum_zero x (Finset.mem_univ x)
  intro x
  have hx := hall x
  rcases mul_eq_zero.mp hx with hdiff | hp0
  · linarith
  · exfalso
    have hpx := hpos x
    rw [hp0, mul_zero] at hpx
    exact lt_irrefl _ hpx

/-- **Chow's Uniqueness Theorem (Bounded-Function `bangCoeff` Form)**. -/
theorem eq_of_isPolyThreshold_of_bangCoeff_eq_bounded {d : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsPolyThreshold d f) {g : (ι → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hbc : ∀ S : Finset ι, S.card ≤ d →
      bangCoeff g S = bangCoeff (fun y ↦ bangSign (f y)) S) :
    ∀ x : ι → Bool, g x = bangSign (f x) := by
  refine eq_of_isPolyThreshold_of_fourierCoeff_eq_bounded hf hg fun S hS ↦ ?_
  rw [fourierCoeff_eq_neg_one_pow_mul_bangCoeff, fourierCoeff_eq_neg_one_pow_mul_bangCoeff,
    hbc S hS]

/-- **Chow's Uniqueness Theorem for Linear Threshold Gates (Bounded-Function Form)**:
every Boolean function computed by a `LinearThresholdGate` is uniquely determined among all bounded
functions `g : (ι → Bool) → [-1, 1]` by its degree-`≤ 1` Fourier moments. -/
theorem eq_of_linearThresholdGate_computes_of_fourierCoeff_eq_bounded
    {lg : LinearThresholdGate ι} {f : (ι → Bool) → Bool} (hf : lg.Computes f)
    {g : (ι → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hfc : ∀ S : Finset ι, S.card ≤ 1 →
      fourierCoeff g S = fourierCoeff (fun y ↦ bangSign (f y)) S) :
    ∀ x : ι → Bool, g x = bangSign (f x) :=
  eq_of_isPolyThreshold_of_fourierCoeff_eq_bounded
    ((isPolyThreshold_one_iff_exists_linearThresholdGate f).mpr ⟨lg, hf⟩) hg hfc

/-- **Chow's Uniqueness Theorem (Boolean-Function Form)**: any degree-`d` PTF `f` is uniquely
determined among all Boolean functions `g : (ι → Bool) → Bool` by its degree-`≤ d` Fourier
moments. -/
theorem eq_of_isPolyThreshold_of_fourierCoeff_eq {d : ℕ} {f g : (ι → Bool) → Bool}
    (hf : IsPolyThreshold d f)
    (hfc : ∀ S : Finset ι, S.card ≤ d →
      fourierCoeff (fun y ↦ bangSign (g y)) S = fourierCoeff (fun y ↦ bangSign (f y)) S) :
    g = f := by
  have heq := eq_of_isPolyThreshold_of_fourierCoeff_eq_bounded hf
    (fun x ↦ (abs_bangSign (g x)).le) hfc
  funext x
  have hx := heq x
  cases hgx : g x <;> cases hfx : f x <;> simp [hgx, hfx, bangSign] at hx ⊢ <;> norm_num at hx

end ChowUniqueness

/-! ### Robust $L^1$ Closeness under Approximate Chow Matching -/

section RobustChow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sub_mul_eq_abs_sub_mul_abs {b : Bool} {gval pval : ℝ}
    (hg : |gval| ≤ 1) (hp : 0 ≤ bangSign b * pval) :
    (bangSign b - gval) * pval = |bangSign b - gval| * |pval| := by
  have h1 : 0 ≤ 1 - bangSign b * gval := by
    have hle : bangSign b * gval ≤ 1 := by
      calc
        bangSign b * gval ≤ |bangSign b * gval| := le_abs_self _
        _ = |bangSign b| * |gval| := abs_mul _ _
        _ = |gval| := by rw [abs_bangSign, one_mul]
        _ ≤ 1 := hg
    linarith
  have habs_diff : |bangSign b - gval| = 1 - bangSign b * gval := by
    have h2 : bangSign b - gval = bangSign b * (1 - bangSign b * gval) := by
      calc
        bangSign b - gval = bangSign b - (bangSign b * bangSign b) * gval := by
          rw [bangSign_mul_self, one_mul]
        _ = bangSign b * (1 - bangSign b * gval) := by ring
    rw [h2, abs_mul, abs_bangSign, one_mul, abs_of_nonneg h1]
  have habs_p : |pval| = bangSign b * pval := by
    rw [← abs_of_nonneg hp, abs_mul, abs_bangSign, one_mul]
  rw [habs_diff, habs_p]
  calc
    (bangSign b - gval) * pval
        = bangSign b * pval - (bangSign b * bangSign b) * gval * pval := by
          rw [bangSign_mul_self]; ring
    _ = (1 - bangSign b * gval) * (bangSign b * pval) := by ring

private lemma expect_abs_sub_mul_abs_eq {d : ℕ} {f : (ι → Bool) → Bool} {p g : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0)
    (hg : ∀ x, |g x| ≤ 1) (hp : ∀ x, 0 ≤ bangSign (f x) * p x) :
    𝔼 x : ι → Bool, |bangSign (f x) - g x| * |p x| =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S := by
  have hpt : ∀ x, |bangSign (f x) - g x| * |p x| = (bangSign (f x) - g x) * p x :=
    fun x ↦ (sub_mul_eq_abs_sub_mul_abs (hg x) (hp x)).symm
  simp_rw [hpt, expect_mul_eq_sum_fourierCoeff_mul, fourierCoeff_sub]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
  have hlt : d < S.card := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hSn
  rw [hpdeg S hlt, mul_zero]

private lemma margin_mul_expect_abs_sub_le {f : (ι → Bool) → Bool} {p g : (ι → Bool) → ℝ}
    {γ : ℝ} (hmarg : ∀ x, γ ≤ bangSign (f x) * p x) :
    γ * (𝔼 x : ι → Bool, |bangSign (f x) - g x|) ≤
      𝔼 x : ι → Bool, |bangSign (f x) - g x| * |p x| := by
  rw [mul_expect]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  have hp_ge : γ ≤ |p x| := by
    calc
      γ ≤ bangSign (f x) * p x := hmarg x
      _ ≤ |bangSign (f x) * p x| := le_abs_self _
      _ = |p x| := by rw [abs_mul, abs_bangSign, one_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hp_ge (abs_nonneg _)

/-- **Margin-Based Robust $L^1$ Chow Closeness ($\ell_2$ Chow error)**:
if `p` has degree `≤ d` and represents `f` with margin `γ > 0` (`γ ≤ bangSign (f x) * p x`), then
any bounded `g` with `|g| ≤ 1` satisfies
`𝔼 |bangSign ∘ f - g| ≤ (‖p‖₂ / γ) * ‖f̂^{≤ d} - ĝ^{≤ d}‖₂`. -/
theorem expect_abs_sub_le_of_margin {d : ℕ} {f : (ι → Bool) → Bool} {p g : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0)
    (hg : ∀ x, |g x| ≤ 1) {γ : ℝ} (hγ : 0 < γ) (hmarg : ∀ x, γ ≤ bangSign (f x) * p x) :
    𝔼 x : ι → Bool, |bangSign (f x) - g x| ≤
      Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) / γ *
        Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) := by
  have hprod := expect_abs_sub_mul_abs_eq hpdeg hg fun x ↦ le_trans hγ.le (hmarg x)
  have hcs : (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
      (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S) ≤
      Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) *
      Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d))
      (fun S ↦ fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S)
      (fun S ↦ fourierCoeff p S)
    have hp2 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), fourierCoeff p S ^ 2 ≤
        𝔼 x : ι → Bool, p x ^ 2 := by
      rw [expect_sq_eq_sum_fourierCoeff_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hsq_le :=
      hcs0.trans (mul_le_mul_of_nonneg_left hp2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    calc
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S
          ≤ Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
              (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) *
                fourierCoeff p S) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
              (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) *
              (𝔼 x : ι → Bool, p x ^ 2)) := Real.sqrt_le_sqrt hsq_le
      _ = _ := Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hmargin_exp := margin_mul_expect_abs_sub_le (g := g) hmarg
  calc
    𝔼 x : ι → Bool, |bangSign (f x) - g x|
        ≤ (Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) *
            Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
              (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2)) / γ :=
          (le_div_iff₀ hγ).mpr (by linarith)
    _ = _ := by ring

/-- **Margin-Based Robust $L^1$ Chow Closeness ($\ell_\infty$ Chow error)**:
if `p` has degree `≤ d` and margin `γ > 0` for `f`, and `|f̂(S) - ĝ(S)| ≤ ε` for all `|S| ≤ d`,
then `𝔼 |bangSign ∘ f - g| ≤ (∑_{|S| ≤ d} |p̂(S)|) * ε / γ`. -/
theorem expect_abs_sub_le_of_margin_linf {d : ℕ} {f : (ι → Bool) → Bool} {p g : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0)
    (hg : ∀ x, |g x| ≤ 1) {γ : ℝ} (hγ : 0 < γ) (hmarg : ∀ x, γ ≤ bangSign (f x) * p x)
    {ε : ℝ} (hε : ∀ S : Finset ι, S.card ≤ d →
      |fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S| ≤ ε) :
    𝔼 x : ι → Bool, |bangSign (f x) - g x| ≤
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |fourierCoeff p S|) * ε / γ := by
  have hprod := expect_abs_sub_mul_abs_eq hpdeg hg fun x ↦ le_trans hγ.le (hmarg x)
  have hsum_le : (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
      (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S) ≤
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |fourierCoeff p S|) * ε := by
    calc
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S
          ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
              |(fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) *
                fourierCoeff p S| := Finset.sum_le_sum fun S _ ↦ le_abs_self _
      _ = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
            |fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S| * |fourierCoeff p S| :=
            Finset.sum_congr rfl fun S _ ↦ abs_mul _ _
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), ε * |fourierCoeff p S| :=
            Finset.sum_le_sum fun S hS ↦
              mul_le_mul_of_nonneg_right (hε S (Finset.mem_filter.mp hS).2) (abs_nonneg _)
      _ = (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |fourierCoeff p S|) * ε := by
            rw [← Finset.mul_sum, mul_comm]
  have hmargin_exp := margin_mul_expect_abs_sub_le (g := g) hmarg
  exact (le_div_iff₀ hγ).mpr (by rw [mul_comm]; exact hmargin_exp.trans (hprod ▸ hsum_le))

/-- **Truncated-Margin Robust $L^1$ Chow Closeness**: without a global margin assumption, for any
degree-`≤ d` polynomial `p` with `0 ≤ bangSign (f x) * p x` everywhere and any `t > 0`,
`𝔼 |bangSign ∘ f - g| ≤ (‖p‖₂ / t) * ‖f̂^{≤ d} - ĝ^{≤ d}‖₂ + 2 * Pr[|p(x)| < t]`. -/
theorem expect_abs_sub_le_of_truncMargin {d : ℕ} {f : (ι → Bool) → Bool} {p g : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0)
    (hg : ∀ x, |g x| ≤ 1) (hp : ∀ x, 0 ≤ bangSign (f x) * p x) {t : ℝ} (ht : 0 < t) :
    𝔼 x : ι → Bool, |bangSign (f x) - g x| ≤
      Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) / t *
        Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) +
        2 * ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι := by
  have hpt : ∀ x : ι → Bool,
      t * |bangSign (f x) - g x| ≤
        |bangSign (f x) - g x| * |p x| +
          2 * t * (if |p x| < t then (1 : ℝ) else 0) := by
    intro x
    have hdiff_le : |bangSign (f x) - g x| ≤ 2 := by
      calc
        |bangSign (f x) - g x| ≤ |bangSign (f x)| + |g x| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (abs_bangSign _).le (hg x)
        _ = 2 := by norm_num
    by_cases hlt : |p x| < t
    · simp only [hlt, ↓reduceIte, mul_one]
      have hnonneg : 0 ≤ |bangSign (f x) - g x| * |p x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith
    · simp only [hlt, ↓reduceIte, mul_zero, add_zero]
      have hge : t ≤ |p x| := not_lt.mp hlt
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hge (abs_nonneg _)
  have hexp_le : t * (𝔼 x : ι → Bool, |bangSign (f x) - g x|) ≤
      𝔼 x : ι → Bool, |bangSign (f x) - g x| * |p x| +
        2 * t * (𝔼 x : ι → Bool, if |p x| < t then (1 : ℝ) else 0) := by
    have h1 : 𝔼 x : ι → Bool, t * |bangSign (f x) - g x| ≤
        𝔼 x : ι → Bool, (|bangSign (f x) - g x| * |p x| +
          2 * t * (if |p x| < t then (1 : ℝ) else 0)) :=
      Finset.expect_le_expect fun x _ ↦ hpt x
    simpa only [mul_expect, Finset.expect_add_distrib] using h1
  have hprod : 𝔼 x : ι → Bool, |bangSign (f x) - g x| * |p x| =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S := by
    have hpt' : ∀ x, |bangSign (f x) - g x| * |p x| = (bangSign (f x) - g x) * p x := fun x ↦
      (sub_mul_eq_abs_sub_mul_abs (hg x) (hp x)).symm
    simp_rw [hpt', expect_mul_eq_sum_fourierCoeff_mul, fourierCoeff_sub]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
    have hlt : d < S.card := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hSn
    rw [hpdeg S hlt, mul_zero]
  have hcs : (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
      (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S) ≤
      Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) *
        Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d))
      (fun S ↦ fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S)
      (fun S ↦ fourierCoeff p S)
    have hp2 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), fourierCoeff p S ^ 2 ≤
        𝔼 x : ι → Bool, p x ^ 2 := by
      rw [expect_sq_eq_sum_fourierCoeff_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _
    have hsq_le : (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S) ^ 2 ≤
        (𝔼 x : ι → Bool, p x ^ 2) *
          (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
            (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) := by
      rw [mul_comm]
      exact hcs0.trans (mul_le_mul_of_nonneg_left hp2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hp_sq_nn : 0 ≤ 𝔼 x : ι → Bool, p x ^ 2 :=
      Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    calc
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) * fourierCoeff p S
          ≤ Real.sqrt ((∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
              (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) *
                fourierCoeff p S) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt ((𝔼 x : ι → Bool, p x ^ 2) *
              (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
                (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2)) :=
            Real.sqrt_le_sqrt hsq_le
      _ = _ := Real.sqrt_mul hp_sq_nn _
  have hprob : 𝔼 x : ι → Bool, (if |p x| < t then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [Finset.sum_boole]
  rw [hprod, hprob] at hexp_le
  have hfinal : (𝔼 x : ι → Bool, |bangSign (f x) - g x|) * t ≤
      Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) *
        Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) +
        2 * (((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
          (2 : ℝ) ^ Fintype.card ι) * t := by
    linarith [hcs, hexp_le]
  calc
    𝔼 x : ι → Bool, |bangSign (f x) - g x|
        ≤ (Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) *
            Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
              (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) +
            2 * (((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
              (2 : ℝ) ^ Fintype.card ι) * t) / t := (le_div_iff₀ ht).mpr hfinal
    _ = Real.sqrt (𝔼 x : ι → Bool, p x ^ 2) / t *
          Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
            (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff g S) ^ 2) +
          2 * ((Finset.univ.filter (fun x : ι → Bool ↦ |p x| < t)).card : ℝ) /
            (2 : ℝ) ^ Fintype.card ι := by
        rw [add_div, mul_div_cancel_right₀ _ ht.ne']
        ring

/-- **Muroga-Weight Robust $L^1$ Chow Closeness for Arbitrary LTFs**:
for any linear threshold gate on `Fin n` computing `f` and bounded `h : (Fin n → Bool) → [-1, 1]`,
`𝔼 |bangSign ∘ f - h| ≤ 3 * √(n + 1) * murogaBound n * ‖f̂^{≤ 1} - ĥ^{≤ 1}‖₂`. -/
theorem expect_abs_sub_le_of_linearThresholdGate_muroga {n : ℕ}
    {lg : LinearThresholdGate (Fin n)} {f : (Fin n → Bool) → Bool} (hf : lg.Computes f)
    {h : (Fin n → Bool) → ℝ} (hh : ∀ x, |h x| ≤ 1) :
    𝔼 x : Fin n → Bool, |bangSign (f x) - h x| ≤
      3 * Real.sqrt (n + 1 : ℝ) * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n *
        Real.sqrt (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ 1),
          (fourierCoeff (fun y ↦ bangSign (f y)) S - fourierCoeff h S) ^ 2) := by
  have hlt : PaperLib.Computability.Circuit.MurogaThreshold.IsLinearThreshold f := by
    refine ⟨{ weights := fun i ↦ 2 * lg.weights i
              threshold := lg.threshold + ∑ i : Fin n, lg.weights i }, fun x ↦ ?_⟩
    rw [← (LinearThresholdGate.computes_iff _ _).mp hf x, LinearThresholdGate.eval_apply]
    have h01_f : PaperLib.Computability.Circuit.MurogaThreshold.boolToZeroOne false = 0 := rfl
    have h01_t : PaperLib.Computability.Circuit.MurogaThreshold.boolToZeroOne true = 1 := rfl
    have hsum : ∑ i : Fin n, (2 * lg.weights i) *
          PaperLib.Computability.Circuit.MurogaThreshold.boolToZeroOne (x i) -
        (lg.threshold + ∑ i : Fin n, lg.weights i) =
        ∑ i : Fin n, lg.weights i * (Matrix.bangSignVec x i : ℝ) - lg.threshold := by
      have hconv : ∀ i : Fin n, (2 * lg.weights i) *
            PaperLib.Computability.Circuit.MurogaThreshold.boolToZeroOne (x i) -
          lg.weights i = lg.weights i * (Matrix.bangSignVec x i : ℝ) := fun i ↦ by
        rw [Matrix.bangSignVec_apply]
        cases hxi : x i
        · rw [h01_f]; norm_num
        · rw [h01_t]; norm_num; ring
      calc
        ∑ i : Fin n, (2 * lg.weights i) *
              PaperLib.Computability.Circuit.MurogaThreshold.boolToZeroOne (x i) -
            (lg.threshold + ∑ i : Fin n, lg.weights i)
            = (∑ i : Fin n, ((2 * lg.weights i) *
                PaperLib.Computability.Circuit.MurogaThreshold.boolToZeroOne (x i) -
                lg.weights i)) - lg.threshold := by
              rw [Finset.sum_sub_distrib]; ring
        _ = _ := by simp_rw [hconv]
    change decide (lg.threshold + ∑ i : Fin n, lg.weights i ≤
        ∑ i : Fin n, (2 * lg.weights i) *
          PaperLib.Computability.Circuit.MurogaThreshold.boolToZeroOne (x i)) =
      decide (lg.threshold ≤ ∑ i : Fin n, lg.weights i * (Matrix.bangSignVec x i : ℝ))
    congr 1
    exact propext ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  obtain ⟨w, θ, heval, hw, hθ⟩ :=
    PaperLib.Computability.Circuit.MurogaThreshold.muroga_integer_weights_pmOne hlt
  let c : Finset (Fin n) → ℝ := fun T ↦
    if T = ∅ then 1 - 2 * (θ : ℝ)
    else if hT : ∃ i : Fin n, T = {i} then 2 * (w hT.choose : ℝ) else 0
  let p : (Fin n → Bool) → ℝ := bangPolyEval c
  have hp_eq : ∀ x, p x =
      2 * (∑ i : Fin n, (w i : ℝ) * (Matrix.bangSignVec x i : ℝ) - (θ : ℝ)) + 1 := by
    intro x
    simp only [p, bangPolyEval_def]
    have hsub : ∀ T : Finset (Fin n), T ∉ insert (∅ : Finset (Fin n))
        (Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n)))) →
        c T * bangMonomial T x = 0 := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hT
      have hT0 : T ≠ ∅ := hT.1
      have hT1 : ¬ ∃ i : Fin n, T = {i} := fun ⟨i, hi⟩ ↦ hT.2 i hi.symm
      simp [c, hT0, hT1]
    rw [← Finset.sum_subset (Finset.subset_univ
        (insert (∅ : Finset (Fin n))
          (Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))))))
        (fun T _ hT ↦ hsub T hT)]
    rw [Finset.sum_insert (by simp), Finset.sum_image]
    · have hc0 : c ∅ = 1 - 2 * (θ : ℝ) := by simp [c]
      rw [hc0, bangMonomial_empty, mul_one]
      have hsum : ∑ j : Fin n, c {j} * bangMonomial {j} x =
          ∑ j : Fin n, 2 * (w j : ℝ) * (Matrix.bangSignVec x j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : ({j} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty j
        have hex : ∃ i : Fin n, ({j} : Finset (Fin n)) = {i} := ⟨j, rfl⟩
        have hch : hex.choose = j := Finset.singleton_injective hex.choose_spec.symm
        simp only [c, hne, ↓reduceIte, hex, ↓reduceDIte, hch, bangMonomial_singleton]
      rw [hsum]
      simp only [mul_sub, Finset.mul_sum, mul_assoc]
      ring
    · intro a _ b _ hab; exact Finset.singleton_injective hab
  have hp_sign : ∀ x, 1 ≤ bangSign (f x) * p x := by
    intro x
    have hx : f x = decide
        (θ ≤ ∑ i : Fin n, w i *
          PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt (x i)) :=
      heval x
    have hpm_f : PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt false = -1 := rfl
    have hpm_t : PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt true = 1 := rfl
    have hint_eq : (∑ i : Fin n, (w i : ℝ) * (Matrix.bangSignVec x i : ℝ) - (θ : ℝ)) =
        (((∑ i : Fin n, w i *
          PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt (x i)) - θ : ℤ) : ℝ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.bangSignVec_apply]
      cases hxi : x i <;> simp [hpm_f, hpm_t]
    rw [hp_eq x]
    by_cases hfx : f x = true
    · rw [hfx, bangSign_true, one_mul]
      rw [hfx] at hx
      have hge : θ ≤ ∑ i : Fin n, w i *
          PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt (x i) :=
        of_decide_eq_true hx.symm
      have h0 : (0 : ℝ) ≤
          ((∑ i : Fin n, w i *
            PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt (x i) -
            θ : ℤ) : ℝ) := by
        exact_mod_cast Int.sub_nonneg.mpr hge
      rw [hint_eq]
      linarith
    · have hfxF : f x = false := Bool.eq_false_iff.mpr hfx
      rw [hfxF, bangSign_false, neg_one_mul]
      rw [hfxF] at hx
      have hlt' : ∑ i : Fin n, w i *
          PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt (x i) < θ :=
        not_le.mp (of_decide_eq_false hx.symm)
      have hle' : (∑ i : Fin n, w i *
          PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt (x i) - θ : ℤ) ≤ -1 := by
        omega
      have h0 :
          ((∑ i : Fin n, w i *
            PaperLib.Computability.Circuit.MurogaThreshold.boolToPmOneInt (x i) -
            θ : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast hle'
      rw [hint_eq]
      linarith
  have hp_deg : ∀ S : Finset (Fin n), 1 < S.card → fourierCoeff p S = 0 := by
    intro S hS
    have hS0 : S ≠ ∅ := by intro hE; rw [hE, card_empty] at hS; exact Nat.not_lt_zero _ hS
    have hS1 : ¬ ∃ i : Fin n, S = {i} := by
      rintro ⟨i, rfl⟩
      simp at hS
    rw [fourierCoeff_eq_neg_one_pow_mul_bangCoeff]
    simp only [p, bangCoeff_bangPolyEval]
    simp [c, hS0, hS1]
  have hm_ge : 1 ≤ PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n :=
    PaperLib.Computability.Circuit.MurogaThreshold.one_le_murogaBound n
  have hp_norm_sq : 𝔼 x : Fin n → Bool, p x ^ 2 ≤
      9 * ((n + 1 : ℝ) *
        PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2) := by
    rw [expect_sq_eq_sum_bangCoeff_sq]
    have hsub : ∀ T : Finset (Fin n), T ∉ insert (∅ : Finset (Fin n))
        (Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n)))) →
        bangCoeff p T ^ 2 = 0 := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hT
      have hT0 : T ≠ ∅ := hT.1
      have hT1 : ¬ ∃ i : Fin n, T = {i} := fun ⟨i, hi⟩ ↦ hT.2 i hi.symm
      simp [p, bangCoeff_bangPolyEval, c, hT0, hT1]
    rw [← Finset.sum_subset (Finset.subset_univ
        (insert (∅ : Finset (Fin n))
          (Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))))))
        (fun T _ hT ↦ hsub T hT)]
    rw [Finset.sum_insert (by simp), Finset.sum_image]
    · have h0_sq : bangCoeff p ∅ ^ 2 ≤
          9 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2 := by
        have h0_eq : bangCoeff p ∅ = 1 - 2 * (θ : ℝ) := by
          simp [p, bangCoeff_bangPolyEval, c]
        have habs : |1 - 2 * (θ : ℝ)| ≤
            3 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by
          calc
            |1 - 2 * (θ : ℝ)| ≤ |1| + |2 * (θ : ℝ)| := abs_sub _ _
            _ = 1 + 2 * |(θ : ℝ)| := by rw [abs_one, abs_mul, abs_of_nonneg (by norm_num)]
            _ ≤ PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n +
                2 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by
                linarith [hm_ge, hθ]
            _ = 3 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by ring
        calc
          bangCoeff p ∅ ^ 2 = |1 - 2 * (θ : ℝ)| ^ 2 := by rw [h0_eq, sq_abs]
          _ ≤ (3 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 9 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2 := by ring
      have h1_sq : ∑ j : Fin n, bangCoeff p {j} ^ 2 ≤
          9 * (n : ℝ) * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2 := by
        have hterm : ∀ j : Fin n, bangCoeff p {j} ^ 2 ≤
            9 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2 := by
          intro j
          have hne : ({j} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty j
          have hex : ∃ i : Fin n, ({j} : Finset (Fin n)) = {i} := ⟨j, rfl⟩
          have hch : hex.choose = j := Finset.singleton_injective hex.choose_spec.symm
          have hj_eq : bangCoeff p {j} = 2 * (w j : ℝ) := by
            simp only [p, bangCoeff_bangPolyEval, c, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
          rw [hj_eq]
          have habs : |2 * (w j : ℝ)| ≤
              3 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by
            calc
              |2 * (w j : ℝ)| = 2 * |(w j : ℝ)| := by
                  rw [abs_mul, abs_of_nonneg (by norm_num)]
              _ ≤ 2 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by
                  linarith [hw j]
              _ ≤ 3 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by
                  linarith [PaperLib.Computability.Circuit.MurogaThreshold.murogaBound_nonneg n]
          calc
            (2 * (w j : ℝ)) ^ 2 = |2 * (w j : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ (3 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = 9 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2 := by ring
        calc
          ∑ j : Fin n, bangCoeff p {j} ^ 2
              ≤ ∑ _j : Fin n,
                  9 * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 9 * (n : ℝ) * PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2 := by
                simp; ring
      linarith
    · intro a _ b _ hab; exact Finset.singleton_injective hab
  have hp_norm_le : Real.sqrt (𝔼 x : Fin n → Bool, p x ^ 2) ≤
      3 * Real.sqrt (n + 1 : ℝ) *
        PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by
    calc
      Real.sqrt (𝔼 x : Fin n → Bool, p x ^ 2)
          ≤ Real.sqrt (9 * ((n + 1 : ℝ) *
              PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2)) :=
            Real.sqrt_le_sqrt hp_norm_sq
      _ = Real.sqrt 9 * (Real.sqrt (n + 1 : ℝ) *
            Real.sqrt (PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n ^ 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = 3 * (Real.sqrt (n + 1 : ℝ) *
            PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
            Real.sqrt_sq (PaperLib.Computability.Circuit.MurogaThreshold.murogaBound_nonneg n)]
      _ = 3 * Real.sqrt (n + 1 : ℝ) *
            PaperLib.Computability.Circuit.MurogaThreshold.murogaBound n := by ring
  have hmarg := expect_abs_sub_le_of_margin hp_deg hh one_pos hp_sign
  rw [div_one] at hmarg
  exact hmarg.trans (mul_le_mul_of_nonneg_right hp_norm_le (Real.sqrt_nonneg _))

end RobustChow

/-! ### Gotsman–Linial and Bruck Weight-from-Margin Bounds -/

section SpectralAndMarginBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma fourierCoeff_bangSign_sq_eq {f : (ι → Bool) → Bool} (S : Finset ι) :
    fourierCoeff (fun x ↦ bangSign (f x)) S ^ 2 =
      fourierCoeff (fun x ↦ signVal (f x)) S ^ 2 := by
  have hfun : (fun x ↦ bangSign (f x)) = fun x ↦ -signVal (f x) := by
    funext x; exact bangSign_eq_neg_signVal (f x)
  rw [hfun, show (fun x ↦ -signVal (f x)) = fun x ↦ (-1 : ℝ) * signVal (f x) by
    funext x; ring, fourierCoeff_const_mul]
  ring

private lemma abs_fourierCoeff_bangSign_eq {f : (ι → Bool) → Bool} (S : Finset ι) :
    |fourierCoeff (fun x ↦ bangSign (f x)) S| =
      |fourierCoeff (fun x ↦ signVal (f x)) S| := by
  have hfun : (fun x ↦ bangSign (f x)) = fun x ↦ -signVal (f x) := by
    funext x; exact bangSign_eq_neg_signVal (f x)
  rw [hfun, show (fun x ↦ -signVal (f x)) = fun x ↦ (-1 : ℝ) * signVal (f x) by
    funext x; ring, fourierCoeff_const_mul, abs_mul, abs_neg, abs_one, one_mul]

/-- **Gotsman–Linial Theorem** [Gotsman–Linial 1994; O'Donnell Thm. 5.9]: every degree-`d`
polynomial threshold function `f` has degree-`≤ d` Fourier weight at least `exp (-2 d)`. -/
theorem gotsman_linial_lowDegreeWeight_ge {d : ℕ} {f : (ι → Bool) → Bool}
    (hf : IsPolyThreshold d f) :
    Real.exp (-(2 * (d : ℝ))) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeff (fun x ↦ bangSign (f x)) S ^ 2 := by
  have hptf : IsPTF d f := (isPolyThreshold_iff_isPTF d f).mp hf
  have hgl := hptf.exp_neg_two_mul_le_sum_fourierCoeff_sq
  simp_rw [fourierCoeff_bangSign_sq_eq]
  exact hgl

/-- **Linear Threshold Level-1 Weight Bound** [O'Donnell Thm. 5.2]: every Boolean function computed
by a `LinearThresholdGate` has degree-`≤ 1` Fourier weight at least `1 / 2`. -/
theorem ltf_levelOneWeight_ge {lg : LinearThresholdGate ι} {f : (ι → Bool) → Bool}
    (hf : lg.Computes f) :
    (1 / 2 : ℝ) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1),
        fourierCoeff (fun x ↦ bangSign (f x)) S ^ 2 := by
  have hptf : IsPTF 1 f :=
    (isPolyThreshold_iff_isPTF 1 f).mp
      ((isPolyThreshold_one_iff_exists_linearThresholdGate f).mpr ⟨lg, hf⟩)
  have hth := hptf.one_half_le_sum_fourierCoeff_sq
  simp_rw [fourierCoeff_bangSign_sq_eq]
  exact hth

/-- **Bruck's Spectral $L^1$ Lower Bound** [Bruck 1990; O'Donnell Thm. 5.10]: every degree-`d`
polynomial threshold function `f` has degree-`≤ d` spectral $\ell_1$ norm at least `1`. -/
theorem bruck_spectralL1_ge_one {d : ℕ} {f : (ι → Bool) → Bool} (hf : IsPolyThreshold d f) :
    1 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
      |fourierCoeff (fun x ↦ bangSign (f x)) S| := by
  have hptf : IsPTF d f := (isPolyThreshold_iff_isPTF d f).mp hf
  have hbr := IsPTFOn.one_le_sum_abs_fourierCoeff hptf
  simp_rw [abs_fourierCoeff_bangSign_eq]
  exact hbr

private lemma margin_le_sum_fourierCoeff_mul {d : ℕ} {f : (ι → Bool) → Bool} {p : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) {γ : ℝ}
    (hmarg : ∀ x, γ ≤ bangSign (f x) * p x) :
    γ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
      fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S := by
  have hexp : γ ≤ 𝔼 x : ι → Bool, bangSign (f x) * p x := by
    calc
      γ = 𝔼 _x : ι → Bool, γ := (Fintype.expect_const γ).symm
      _ ≤ 𝔼 x : ι → Bool, bangSign (f x) * p x := Finset.expect_le_expect fun x _ ↦ hmarg x
  rw [expect_mul_eq_sum_fourierCoeff_mul] at hexp
  have hsum : ∑ S : Finset ι, fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hSn ↦ ?_
    have hlt : d < S.card := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hSn
    rw [hpdeg S hlt, mul_zero]
  rwa [← hsum]

/-- **Bruck $L^2$ Weight-from-Margin Bound**: if `p` has degree `≤ d` and represents `f` with margin
`γ ≥ 0`, then `γ ^ 2 ≤ (∑_{|S| ≤ d} f̂(S) ^ 2) * 𝔼[p ^ 2]`. -/
theorem bruck_l2Weight_from_margin {d : ℕ} {f : (ι → Bool) → Bool} {p : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) {γ : ℝ} (hγ : 0 ≤ γ)
    (hmarg : ∀ x, γ ≤ bangSign (f x) * p x) :
    γ ^ 2 ≤
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeff (fun x ↦ bangSign (f x)) S ^ 2) *
      (𝔼 x : ι → Bool, p x ^ 2) := by
  have h1 := margin_le_sum_fourierCoeff_mul hpdeg hmarg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d))
    (fun S ↦ fourierCoeff (fun x ↦ bangSign (f x)) S) (fun S ↦ fourierCoeff p S)
  have hp2 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), fourierCoeff p S ^ 2 ≤
      𝔼 x : ι → Bool, p x ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ sq_nonneg _
  calc
    γ ^ 2 ≤ (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S) ^ 2 :=
      pow_le_pow_left₀ hγ h1 2
    _ ≤ (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          fourierCoeff (fun x ↦ bangSign (f x)) S ^ 2) *
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), fourierCoeff p S ^ 2) := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hp2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Bruck $\ell_1$ Spectral Weight-from-Margin Bound**: if `p` has degree `≤ d` and represents `f`
with margin `γ`, and `|f̂(S)| ≤ M` for all `|S| ≤ d`, then `γ ≤ M * ∑_{|S| ≤ d} |p̂(S)|`. -/
theorem bruck_l1Weight_from_margin {d : ℕ} {f : (ι → Bool) → Bool} {p : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) {γ M : ℝ}
    (hmarg : ∀ x, γ ≤ bangSign (f x) * p x)
    (hM : ∀ S : Finset ι, S.card ≤ d → |fourierCoeff (fun x ↦ bangSign (f x)) S| ≤ M) :
    γ ≤ M * ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |fourierCoeff p S| := by
  have h1 := margin_le_sum_fourierCoeff_mul hpdeg hmarg
  calc
    γ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S := h1
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        |fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S| :=
      Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        |fourierCoeff (fun x ↦ bangSign (f x)) S| * |fourierCoeff p S| := by
      refine Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), M * |fourierCoeff p S| := by
      refine Finset.sum_le_sum fun S hS ↦
        mul_le_mul_of_nonneg_right (hM S (Finset.mem_filter.mp hS).2) (abs_nonneg _)
    _ = M * ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |fourierCoeff p S| := by
      rw [← Finset.mul_sum]

/-- **Bruck $\ell_\infty$ Coefficient-from-Margin Bound**: if `p` has degree `≤ d` and represents
`f` with margin `γ`, and `|p̂(S)| ≤ M` for all `|S| ≤ d`, then
`γ ≤ (∑_{|S| ≤ d} |f̂(S)|) * M`. -/
theorem bruck_linfWeight_from_margin {d : ℕ} {f : (ι → Bool) → Bool} {p : (ι → Bool) → ℝ}
    (hpdeg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0) {γ M : ℝ}
    (hmarg : ∀ x, γ ≤ bangSign (f x) * p x)
    (hM : ∀ S : Finset ι, S.card ≤ d → |fourierCoeff p S| ≤ M) :
    γ ≤ (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        |fourierCoeff (fun x ↦ bangSign (f x)) S|) * M := by
  have h1 := margin_le_sum_fourierCoeff_mul hpdeg hmarg
  calc
    γ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S := h1
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        |fourierCoeff (fun x ↦ bangSign (f x)) S * fourierCoeff p S| :=
      Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        |fourierCoeff (fun x ↦ bangSign (f x)) S| * |fourierCoeff p S| := by
      refine Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        |fourierCoeff (fun x ↦ bangSign (f x)) S| * M := by
      refine Finset.sum_le_sum fun S hS ↦
        mul_le_mul_of_nonneg_left (hM S (Finset.mem_filter.mp hS).2) (abs_nonneg _)
    _ = (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        |fourierCoeff (fun x ↦ bangSign (f x)) S|) * M := by
      rw [← Finset.sum_mul]

/-- **Bruck Integer-Weight Lower Bounds** [Bruck 1990]: if `p` has integer coefficients `w S ∈ ℤ`
for `|S| ≤ d`, vanishes nowhere on the cube, and agrees in sign with `f`, then every point has
margin `1 ≤ bangSign (f x) * p x`, yielding both
`1 ≤ (∑_{|S| ≤ d} f̂(S)^2) * 𝔼[p^2]` and `1 ≤ M * ∑_{|S| ≤ d} |w S|` whenever `|f̂(S)| ≤ M`. -/
theorem bruck_integer_weight_lower_bounds {d : ℕ} {f : (ι → Bool) → Bool} (w : Finset ι → ℤ)
    (hp_ne : ∀ x : ι → Bool,
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        (w S : ℝ) * bangMonomial S x) ≠ 0)
    (hp_sign : ∀ x : ι → Bool,
      0 ≤ bangSign (f x) *
        (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
          (w S : ℝ) * bangMonomial S x))
    {M : ℝ} (hM : ∀ S : Finset ι, S.card ≤ d →
      |fourierCoeff (fun x ↦ bangSign (f x)) S| ≤ M) :
    let p : (ι → Bool) → ℝ := fun x ↦
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), (w S : ℝ) * bangMonomial S x
    (1 ≤ (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
        fourierCoeff (fun x ↦ bangSign (f x)) S ^ 2) * (𝔼 x : ι → Bool, p x ^ 2)) ∧
      (1 ≤ M * ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |(w S : ℝ)|) := by
  intro p
  have hp_deg : ∀ S : Finset ι, d < S.card → fourierCoeff p S = 0 := by
    intro S hS
    let pg : PolynomialThresholdGate ι :=
      { coeffs := fun T ↦ (w T : ℝ), degree := d, threshold := 0 }
    have hpoly : p = pg.poly := by funext x; rfl
    rw [hpoly]
    exact pg.fourierCoeff_poly_eq_zero_of_lt hS
  have hmarg : ∀ x : ι → Bool, 1 ≤ bangSign (f x) * p x := by
    intro x
    let zval : ℤ := ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
      w S * ∏ i ∈ S, (if x i then (1 : ℤ) else -1)
    have hp_int : p x = (zval : ℝ) := by
      simp only [p, zval]
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [bangMonomial_def]
      congr 1
    have hzne : zval ≠ 0 := by
      intro hz0
      apply hp_ne x
      change p x = 0
      rw [hp_int, hz0]
      simp
    have habs_int : (1 : ℝ) ≤ |p x| := by
      rw [hp_int, ← Int.cast_abs]
      have hzabs : (1 : ℤ) ≤ |zval| := Int.one_le_abs hzne
      exact_mod_cast hzabs
    have hnn := hp_sign x
    change 0 ≤ bangSign (f x) * p x at hnn
    rwa [← abs_of_nonneg hnn, abs_mul, abs_bangSign, one_mul]
  have hl2 := bruck_l2Weight_from_margin hp_deg zero_le_one hmarg
  rw [one_pow] at hl2
  have hl1 := bruck_l1Weight_from_margin hp_deg hmarg hM
  have hcoeff_sum : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |fourierCoeff p S| =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d), |(w S : ℝ)| := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hp_exp : p = bangPolyEval (fun T : Finset ι ↦ if T.card ≤ d then (w T : ℝ) else 0) := by
      funext x
      simp only [p, bangPolyEval_def, sum_filter, ite_mul, zero_mul]
    rw [← abs_bangCoeff_eq_abs_fourierCoeff, hp_exp, bangCoeff_bangPolyEval]
    simp [(Finset.mem_filter.mp hS).2]
  rw [hcoeff_sum] at hl1
  exact ⟨hl2, hl1⟩

end SpectralAndMarginBounds

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Active degree-`2` PTF witness: two-variable parity `fun x : Fin 2 → Bool ↦ xor (x 0) (x 1)` is a
degree-`2` polynomial threshold function (via `1 ≤ -(bangSignVec x 0 * bangSignVec x 1)`) yet is
not computable by any degree-`1` linear threshold gate. -/
theorem exists_isPolyThreshold_fin2_parity_separation :
    let f : (Fin 2 → Bool) → Bool := fun x ↦ xor (x 0) (x 1)
    IsPolyThreshold 2 f ∧ ¬ IsPolyThreshold 1 f := by
  intro f
  let pg : PolynomialThresholdGate (Fin 2) :=
    { coeffs := fun S ↦ if S = {0, 1} then -1 else 0, degree := 2, threshold := 0 }
  refine ⟨⟨pg, le_rfl, fun x ↦ ?_⟩, ?_⟩
  · have hpoly : pg.poly x =
        -((Matrix.bangSignVec x 0 : ℝ) * (Matrix.bangSignVec x 1 : ℝ)) := by
      rw [PolynomialThresholdGate.poly_def]
      have hmem : ({0, 1} : Finset (Fin 2)) ∈
          Finset.univ.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 2) := by
        simp
      rw [Finset.sum_eq_single ({0, 1} : Finset (Fin 2))]
      · cases hx0 : x 0 <;> cases hx1 : x 1 <;>
          simp [pg, bangMonomial_def, Matrix.bangSignVec_apply, hx0, hx1]
      · intro S _ hSne; simp [pg, hSne]
      · intro hnm; exact absurd hmem hnm
    rw [PolynomialThresholdGate.eval_apply, hpoly]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [f, pg, Matrix.bangSignVec_apply, hx0, hx1]
  · rw [isPolyThreshold_one_iff_exists_linearThresholdGate]
    rintro ⟨lg, hcomp⟩
    have hcomp' := (LinearThresholdGate.computes_iff _ _).mp hcomp
    have h00 := hcomp' (fun _ ↦ false)
    have h11 := hcomp' (fun _ ↦ true)
    have h10 := hcomp' ![true, false]
    have h01 := hcomp' ![false, true]
    simp only [f, LinearThresholdGate.eval_apply, Fin.sum_univ_two, Matrix.bangSignVec_apply]
      at h00 h11 h10 h01
    have hc00 : lg.weights 0 * (-1) + lg.weights 1 * (-1) < lg.threshold := by
      simpa using of_decide_eq_false h00
    have hc11 : lg.weights 0 * 1 + lg.weights 1 * 1 < lg.threshold := by
      simpa using of_decide_eq_false h11
    have hc10 : lg.threshold ≤ lg.weights 0 * 1 + lg.weights 1 * (-1) := by
      simpa using of_decide_eq_true h10
    have hc01 : lg.threshold ≤ lg.weights 0 * (-1) + lg.weights 1 * 1 := by
      simpa using of_decide_eq_true h01
    linarith

end Witnesses

end PaperLib.BooleanCircuit

