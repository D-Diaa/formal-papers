/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.RatFunc.Derivative

import Mathlib.RingTheory.Polynomial.Content

/-!
# Three-Term Generalized Abel Differential Equations

This module develops the algebraic theory of three-term generalized Abel differential equations
$$x' = A_3(t) x^{n_3} + A_2(t) x^{n_2} + A_1(t) x^{n_1}$$
over an arbitrary base field $k$, where $1 < n_1 < n_2 < n_3$ are integers and
$A_1, A_2, A_3 \in k[t]$ are nonzero polynomials. Solutions are studied in the rational function
field `RatFunc k` with respect to the formal derivation `RatFunc.deriv`.

## Main definitions

- `PaperLib.RatFunc.ThreeTermAbelEquation`: equation data $(n_1, n_2, n_3, A_1, A_2, A_3)$ with
  $1 < n_1 < n_2 < n_3$ and nonzero polynomial coefficients $A_1, A_2, A_3 \in k[t]$.
- `PaperLib.RatFunc.ThreeTermAbelEquation.a₁`, `a₂`, `a₃`, `α₁`, `α₂`, `α₃`: degrees and leading
  coefficients of $A_1, A_2, A_3$.
- `PaperLib.RatFunc.ThreeTermAbelEquation.IsRatSol`, `IsNonconstRatSol`, `IsDenomSolPoly`:
  rational solutions, nonconstant rational solutions, and denominator solution polynomials.

## Main results

- `PaperLib.RatFunc.ThreeTermAbelEquation.isRatSol_div_iff_poly`: polynomial clearing identity for
  rational solutions $x = q / p$.
- `PaperLib.RatFunc.ThreeTermAbelEquation.isRatSol_div_iff`: in characteristic zero, coprime
  rational solutions $x = q / p$ with monic $q$ satisfy $q = 1$ and `IsDenomSolPoly`.
- `PaperLib.RatFunc.ThreeTermAbelEquation.isRatSol_inv_iff`, `isRatSol_inv_iff_A₃_eq`:
  characterizations of reciprocal polynomial solutions $x = 1 / p$.
- `PaperLib.RatFunc.ThreeTermAbelEquation.pow_dvd_A₃_of_isRatSol_inv`, `natDegree_mul_le_a₃`:
  divisibility $p^{n_3 - n_2} \mid A_3$ and degree bound $(n_3 - n_2) \deg p \le a_3$.
- `PaperLib.RatFunc.ThreeTermAbelEquation.existsUnique_denom_of_isNonconstRatSol`,
  `exists_denom_of_isNonconstRatSol`: unique reciprocal polynomial form of nonconstant rational
  solutions in characteristic zero.
- `PaperLib.RatFunc.ThreeTermAbelEquation.scaled_isRatSol_iff`: scaling criterion for a nonzero
  scalar multiple $\alpha / p$ of a reciprocal solution $1 / p$.
- `PaperLib.RatFunc.ThreeTermAbelEquation.finite_isNonconstRatSol`, `finite_isRatSol`: finiteness
  of the sets of nonconstant and all rational solutions in characteristic zero.

## References

* [M. Rosen, *Number Theory in Function Fields*][rosen2002] (2002), Springer-Verlag New York, Ch. 1,
  ISBN 978-0-387-95335-9.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. IV, Sections 1–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Abel differential equation, rational function field, rational solutions, polynomial differentiation
-/

public section

open scoped Polynomial

namespace PaperLib.RatFunc

/-- A three-term generalized Abel differential equation
$x' = A_3(t) x^{n_3} + A_2(t) x^{n_2} + A_1(t) x^{n_1}$ with integer exponents
$1 < n_1 < n_2 < n_3$ and nonzero polynomial coefficients $A_1, A_2, A_3 \in k[t]$. -/
@[ext]
structure ThreeTermAbelEquation (k : Type*) [Field k] where
  /-- Smallest exponent $n_1 > 1$. -/
  n₁ : ℕ
  /-- Middle exponent $n_2 > n_1$. -/
  n₂ : ℕ
  /-- Largest exponent $n_3 > n_2$. -/
  n₃ : ℕ
  /-- Assumption $1 < n_1$. -/
  hn₁ : 1 < n₁
  /-- Assumption $n_1 < n_2$. -/
  hn₂ : n₁ < n₂
  /-- Assumption $n_2 < n_3$. -/
  hn₃ : n₂ < n₃
  /-- Coefficient polynomial $A_1(t)$. -/
  A₁ : Polynomial k
  /-- Coefficient polynomial $A_2(t)$. -/
  A₂ : Polynomial k
  /-- Coefficient polynomial $A_3(t)$. -/
  A₃ : Polynomial k
  /-- Nonzeroness of $A_1$. -/
  hA₁ : A₁ ≠ 0
  /-- Nonzeroness of $A_2$. -/
  hA₂ : A₂ ≠ 0
  /-- Nonzeroness of $A_3$. -/
  hA₃ : A₃ ≠ 0

namespace ThreeTermAbelEquation

variable {k : Type*} [Field k] (eq : ThreeTermAbelEquation k)

/-- Degree $a_1 := \deg A_1$. -/
@[expose] def a₁ : ℕ := eq.A₁.natDegree

/-- Degree $a_2 := \deg A_2$. -/
@[expose] def a₂ : ℕ := eq.A₂.natDegree

/-- Degree $a_3 := \deg A_3$. -/
@[expose] def a₃ : ℕ := eq.A₃.natDegree

/-- Leading coefficient $\alpha_1 := \mathrm{lc}(A_1)$. -/
@[expose] def α₁ : k := eq.A₁.leadingCoeff

/-- Leading coefficient $\alpha_2 := \mathrm{lc}(A_2)$. -/
@[expose] def α₂ : k := eq.A₂.leadingCoeff

/-- Leading coefficient $\alpha_3 := \mathrm{lc}(A_3)$. -/
@[expose] def α₃ : k := eq.A₃.leadingCoeff

/-- Definitional characterization of `a₁`. -/
theorem a₁_def : eq.a₁ = eq.A₁.natDegree := rfl

/-- Definitional characterization of `a₂`. -/
theorem a₂_def : eq.a₂ = eq.A₂.natDegree := rfl

/-- Definitional characterization of `a₃`. -/
theorem a₃_def : eq.a₃ = eq.A₃.natDegree := rfl

/-- Definitional characterization of `α₁`. -/
theorem α₁_def : eq.α₁ = eq.A₁.leadingCoeff := rfl

/-- Definitional characterization of `α₂`. -/
theorem α₂_def : eq.α₂ = eq.A₂.leadingCoeff := rfl

/-- Definitional characterization of `α₃`. -/
theorem α₃_def : eq.α₃ = eq.A₃.leadingCoeff := rfl

/-- The leading coefficient $\alpha_1$ of $A_1$ is nonzero. -/
theorem α₁_ne_zero : eq.α₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr eq.hA₁

/-- The leading coefficient $\alpha_2$ of $A_2$ is nonzero. -/
theorem α₂_ne_zero : eq.α₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr eq.hA₂

/-- The leading coefficient $\alpha_3$ of $A_3$ is nonzero. -/
theorem α₃_ne_zero : eq.α₃ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr eq.hA₃

/-- Strict inequality $n_1 < n_3$. -/
theorem n₁_lt_n₃ : eq.n₁ < eq.n₃ := eq.hn₂.trans eq.hn₃

/-- Lower bound $2 \le n_1$. -/
theorem two_le_n₁ : 2 ≤ eq.n₁ := eq.hn₁

/-- Lower bound $3 \le n_2$. -/
theorem three_le_n₂ : 3 ≤ eq.n₂ := by have := eq.hn₁; have := eq.hn₂; omega

/-- Lower bound $4 \le n_3$. -/
theorem four_le_n₃ : 4 ≤ eq.n₃ := by
  have := eq.hn₁; have := eq.hn₂; have := eq.hn₃; omega

/-- Predicate expressing that `x : RatFunc k` is a rational solution of `eq`:
`x' = A₃(t) x^n₃ + A₂(t) x^n₂ + A₁(t) x^n₁`. -/
def IsRatSol (x : RatFunc k) : Prop :=
  RatFunc.deriv x =
    algebraMap k[X] (RatFunc k) eq.A₃ * x ^ eq.n₃ +
      algebraMap k[X] (RatFunc k) eq.A₂ * x ^ eq.n₂ +
      algebraMap k[X] (RatFunc k) eq.A₁ * x ^ eq.n₁

/-- Predicate expressing that `x : RatFunc k` is a nonconstant rational solution of `eq`. -/
def IsNonconstRatSol (x : RatFunc k) : Prop :=
  eq.IsRatSol x ∧ ¬ ∃ c : k, x = RatFunc.C c

/-- Unfolding lemma for `IsRatSol`. -/
theorem isRatSol_iff (x : RatFunc k) :
    eq.IsRatSol x ↔
      RatFunc.deriv x =
        algebraMap k[X] (RatFunc k) eq.A₃ * x ^ eq.n₃ +
          algebraMap k[X] (RatFunc k) eq.A₂ * x ^ eq.n₂ +
          algebraMap k[X] (RatFunc k) eq.A₁ * x ^ eq.n₁ := Iff.rfl

/-- Unfolding lemma for `IsNonconstRatSol`. -/
theorem isNonconstRatSol_iff (x : RatFunc k) :
    eq.IsNonconstRatSol x ↔ eq.IsRatSol x ∧ ¬ ∃ c : k, x = RatFunc.C c := Iff.rfl

/-- Polynomial equation satisfied by `p` when `x = 1/p` solves `eq`. -/
def IsDenomSolPoly (p : Polynomial k) : Prop :=
  p ^ (eq.n₃ - 2) * p.derivative + eq.A₃ + eq.A₂ * p ^ (eq.n₃ - eq.n₂) +
    eq.A₁ * p ^ (eq.n₃ - eq.n₁) = 0

/-- Unfolding lemma for `IsDenomSolPoly`. -/
theorem isDenomSolPoly_iff (p : Polynomial k) :
    eq.IsDenomSolPoly p ↔
      p ^ (eq.n₃ - 2) * p.derivative + eq.A₃ + eq.A₂ * p ^ (eq.n₃ - eq.n₂) +
        eq.A₁ * p ^ (eq.n₃ - eq.n₁) = 0 := Iff.rfl

/-- Polynomial characterization of rational solutions $x = q / p$ with nonzero denominator
$p \in k[t]$, obtained by clearing denominators in the differential equation. -/
theorem isRatSol_div_iff_poly {p q : Polynomial k} (hp : p ≠ 0) :
    eq.IsRatSol (algebraMap k[X] (RatFunc k) q / algebraMap k[X] (RatFunc k) p) ↔
      p ^ (eq.n₃ - 2) * (q.derivative * p - q * p.derivative) =
        eq.A₃ * q ^ eq.n₃ + eq.A₂ * q ^ eq.n₂ * p ^ (eq.n₃ - eq.n₂) +
          eq.A₁ * q ^ eq.n₁ * p ^ (eq.n₃ - eq.n₁) := by
  let ι := algebraMap k[X] (RatFunc k)
  have hpR : ι p ≠ 0 := RatFunc.algebraMap_ne_zero hp
  have hpow : ι p ^ eq.n₃ ≠ 0 := pow_ne_zero _ hpR
  have hn3_2 : eq.n₃ - 2 + 2 = eq.n₃ := by have := eq.four_le_n₃; omega
  have hn2 : eq.n₂ + (eq.n₃ - eq.n₂) = eq.n₃ := by have := eq.hn₃; omega
  have hn1 : eq.n₁ + (eq.n₃ - eq.n₁) = eq.n₃ := by have := eq.n₁_lt_n₃; omega
  -- Step 1: apply the quotient rule and multiply both sides by the nonzero denominator `p ^ n₃`.
  rw [isRatSol_iff, RatFunc.deriv_div, ← (RatFunc.algebraMap_injective k).eq_iff]
  change ι (q.derivative * p - q * p.derivative) / ι (p ^ 2) =
      ι eq.A₃ * (ι q / ι p) ^ eq.n₃ + ι eq.A₂ * (ι q / ι p) ^ eq.n₂ +
        ι eq.A₁ * (ι q / ι p) ^ eq.n₁ ↔ _
  rw [← mul_left_inj' hpow]
  -- Step 2: cancel denominators on both sides using the exponent decompositions.
  have hL : ι (q.derivative * p - q * p.derivative) / ι (p ^ 2) * ι p ^ eq.n₃ =
      ι (p ^ (eq.n₃ - 2) * (q.derivative * p - q * p.derivative)) := by
    rw [map_mul, map_pow, map_pow]
    conv_lhs => rw [← hn3_2, pow_add]
    rw [← mul_assoc, mul_comm (_ / _), mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hpR)]
  have hterm (A : Polynomial k) (m : ℕ) (hm : m + (eq.n₃ - m) = eq.n₃) :
      ι A * (ι q / ι p) ^ m * ι p ^ eq.n₃ = ι (A * q ^ m * p ^ (eq.n₃ - m)) := by
    rw [div_pow]
    conv_lhs => rw [← hm, pow_add]
    rw [mul_assoc, ← mul_assoc (ι q ^ m / ι p ^ m), div_mul_cancel₀ _ (pow_ne_zero m hpR)]
    simp only [map_mul, map_pow]
    ring
  rw [hL, add_mul, add_mul, hterm eq.A₃ eq.n₃ (by omega), hterm eq.A₂ eq.n₂ hn2,
    hterm eq.A₁ eq.n₁ hn1, Nat.sub_self, pow_zero, mul_one, ← map_add, ← map_add]

/-- Characterization of rational solutions $x = q / p$ in characteristic zero with $p \ne 0$,
$p$ and $q$ coprime, and $q$ monic: $x$ solves the equation iff $q = 1$ and $p$ satisfies the
denominator polynomial differential equation. -/
theorem isRatSol_div_iff [CharZero k] {p q : Polynomial k} (hp : p ≠ 0)
    (hcop : IsCoprime p q) (hmon : q.Monic) :
    eq.IsRatSol (algebraMap k[X] (RatFunc k) q / algebraMap k[X] (RatFunc k) p) ↔
      q = 1 ∧ eq.IsDenomSolPoly p := by
  rw [eq.isRatSol_div_iff_poly hp, isDenomSolPoly_iff]
  constructor
  · intro hpoly
    -- Step 1: deduce `q ∣ q'` from coprimality with `p` and divisibility of the right-hand side.
    have hq_rhs : q ∣ eq.A₃ * q ^ eq.n₃ + eq.A₂ * q ^ eq.n₂ * p ^ (eq.n₃ - eq.n₂) +
        eq.A₁ * q ^ eq.n₁ * p ^ (eq.n₃ - eq.n₁) := by
      have hn3 : eq.n₃ ≠ 0 := by have := eq.four_le_n₃; omega
      have hn2 : eq.n₂ ≠ 0 := by have := eq.three_le_n₂; omega
      have hn1 : eq.n₁ ≠ 0 := by have := eq.two_le_n₁; omega
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact dvd_mul_of_dvd_right (dvd_pow_self q hn3) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q hn2) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q hn1) _) _
    rw [← hpoly] at hq_rhs
    have hq_diff : q ∣ q.derivative * p - q * p.derivative :=
      hcop.symm.pow_right.dvd_of_dvd_mul_left hq_rhs
    have hq_qp : q ∣ q.derivative * p := by
      simpa using dvd_add hq_diff (dvd_mul_right q p.derivative)
    have hq_q' : q ∣ q.derivative := hcop.symm.dvd_of_dvd_mul_right hq_qp
    -- Step 2: in characteristic zero, `q ∣ q'` forces `deg q = 0`, hence `q = 1` by monicity.
    have hq_deg : q.natDegree = 0 := by
      by_contra hpos
      have hderiv_ne : q.derivative ≠ 0 := fun hz ↦ hpos (Polynomial.derivative_eq_zero.mp hz)
      have hle := Polynomial.natDegree_le_of_dvd hq_q' hderiv_ne
      have hlt := Polynomial.natDegree_derivative_lt hpos
      omega
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hq_deg
    refine ⟨hq_one, ?_⟩
    subst hq_one
    simp only [Polynomial.derivative_one, zero_mul, one_mul, zero_sub, one_pow, mul_one] at hpoly
    linear_combination -hpoly
  · rintro ⟨rfl, hden⟩
    simp only [Polynomial.derivative_one, zero_mul, one_mul, zero_sub, one_pow, mul_one]
    linear_combination -hden

/-- Characterization of rational solutions of the form $x = 1 / p$. -/
theorem isRatSol_inv_iff {p : Polynomial k} (hp : p ≠ 0) :
    eq.IsRatSol (algebraMap k[X] (RatFunc k) p)⁻¹ ↔ eq.IsDenomSolPoly p := by
  rw [← one_div, ← map_one (algebraMap k[X] (RatFunc k)), eq.isRatSol_div_iff_poly hp,
    isDenomSolPoly_iff]
  simp only [Polynomial.derivative_one, zero_mul, one_mul, zero_sub, one_pow, mul_one]
  constructor <;> intro h <;> linear_combination -h

/-- Rearranged polynomial identity for a solution $x = 1 / p$:
$A_3 = -p^{n_3 - n_2}(p^{n_2 - 2} p' + A_1 p^{n_2 - n_1} + A_2)$. -/
theorem isRatSol_inv_iff_A₃_eq {p : Polynomial k} (hp : p ≠ 0) :
    eq.IsRatSol (algebraMap k[X] (RatFunc k) p)⁻¹ ↔
      eq.A₃ = -(p ^ (eq.n₃ - eq.n₂) *
        (p ^ (eq.n₂ - 2) * p.derivative + eq.A₁ * p ^ (eq.n₂ - eq.n₁) + eq.A₂)) := by
  rw [eq.isRatSol_inv_iff hp, isDenomSolPoly_iff]
  have h1 : eq.n₃ - eq.n₂ + (eq.n₂ - 2) = eq.n₃ - 2 := by
    have := eq.three_le_n₂; have := eq.hn₃; omega
  have h2 : eq.n₃ - eq.n₂ + (eq.n₂ - eq.n₁) = eq.n₃ - eq.n₁ := by
    have := eq.hn₂; have := eq.hn₃; omega
  have hid : p ^ (eq.n₃ - eq.n₂) *
      (p ^ (eq.n₂ - 2) * p.derivative + eq.A₁ * p ^ (eq.n₂ - eq.n₁) + eq.A₂) =
      p ^ (eq.n₃ - 2) * p.derivative + eq.A₂ * p ^ (eq.n₃ - eq.n₂) +
        eq.A₁ * p ^ (eq.n₃ - eq.n₁) := by
    calc
      p ^ (eq.n₃ - eq.n₂) *
          (p ^ (eq.n₂ - 2) * p.derivative + eq.A₁ * p ^ (eq.n₂ - eq.n₁) + eq.A₂)
        = (p ^ (eq.n₃ - eq.n₂) * p ^ (eq.n₂ - 2)) * p.derivative +
            eq.A₁ * (p ^ (eq.n₃ - eq.n₂) * p ^ (eq.n₂ - eq.n₁)) +
            eq.A₂ * p ^ (eq.n₃ - eq.n₂) := by ring
      _ = p ^ (eq.n₃ - 2) * p.derivative + eq.A₂ * p ^ (eq.n₃ - eq.n₂) +
            eq.A₁ * p ^ (eq.n₃ - eq.n₁) := by
            rw [← pow_add, h1, ← pow_add, h2]
            ring
  rw [hid]
  constructor <;> intro h <;> linear_combination h

/-- Divisibility $p^{n_3 - n_2} \mid A_3$ for any rational solution $x = 1 / p$. -/
theorem pow_dvd_A₃_of_isRatSol_inv {p : Polynomial k} (hp : p ≠ 0)
    (hsol : eq.IsRatSol (algebraMap k[X] (RatFunc k) p)⁻¹) :
    p ^ (eq.n₃ - eq.n₂) ∣ eq.A₃ := by
  rw [(eq.isRatSol_inv_iff_A₃_eq hp).mp hsol]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- Degree bound $(n_3 - n_2) \deg p \le a_3$ for any rational solution $x = 1 / p$. -/
theorem natDegree_mul_le_a₃ {p : Polynomial k} (hp : p ≠ 0)
    (hsol : eq.IsRatSol (algebraMap k[X] (RatFunc k) p)⁻¹) :
    p.natDegree * (eq.n₃ - eq.n₂) ≤ eq.a₃ := by
  have hdvd := eq.pow_dvd_A₃_of_isRatSol_inv hp hsol
  have hle := Polynomial.natDegree_le_of_dvd hdvd eq.hA₃
  rwa [Polynomial.natDegree_pow, mul_comm] at hle

/-- Every nonconstant rational solution in characteristic zero has the form $x = 1 / p$ with a
unique nonzero polynomial $p$ of degree at least $1$ satisfying `IsDenomSolPoly eq p`. -/
theorem existsUnique_denom_of_isNonconstRatSol [CharZero k] {x : RatFunc k}
    (hx : eq.IsNonconstRatSol x) :
    ∃! p : Polynomial k, p ≠ 0 ∧ 1 ≤ p.natDegree ∧
      x = (algebraMap k[X] (RatFunc k) p)⁻¹ ∧ eq.IsDenomSolPoly p := by
  rcases hx with ⟨hsol, hnc⟩
  have hx0 : x ≠ 0 := fun hz ↦ hnc ⟨0, by simp [hz]⟩
  have hnum0 : x.num ≠ 0 := RatFunc.num_ne_zero hx0
  have hden0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  -- Step 1: normalize `x = x.num / x.denom` so that the numerator `q` is monic.
  set u : k := x.num.leadingCoeff
  have hu : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hnum0
  set q : Polynomial k := x.num * Polynomial.C u⁻¹
  set p : Polynomial k := x.denom * Polynomial.C u⁻¹
  have hCu0 : Polynomial.C u⁻¹ ≠ 0 := Polynomial.C_ne_zero.mpr (inv_ne_zero hu)
  have hp0 : p ≠ 0 := mul_ne_zero hden0 hCu0
  have hqmon : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hnum0
  have hcop : IsCoprime p q := by
    have hunit : IsUnit (Polynomial.C u⁻¹) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hu))
    exact (isCoprime_mul_unit_right_left hunit _ _).mpr
      ((isCoprime_mul_unit_right_right hunit _ _).mpr (RatFunc.isCoprime_num_denom x).symm)
  have hx_eq : x = algebraMap k[X] (RatFunc k) q / algebraMap k[X] (RatFunc k) p := by
    have huR : algebraMap k[X] (RatFunc k) (Polynomial.C u⁻¹) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hCu0
    calc
      x = algebraMap k[X] (RatFunc k) x.num / algebraMap k[X] (RatFunc k) x.denom :=
        (RatFunc.num_div_denom x).symm
      _ = (algebraMap k[X] (RatFunc k) x.num * algebraMap k[X] (RatFunc k) (Polynomial.C u⁻¹)) /
            (algebraMap k[X] (RatFunc k) x.denom *
              algebraMap k[X] (RatFunc k) (Polynomial.C u⁻¹)) := by
          rw [mul_div_mul_right _ _ huR]
      _ = algebraMap k[X] (RatFunc k) q / algebraMap k[X] (RatFunc k) p := by
          simp only [q, p, map_mul]
  -- Step 2: apply coprime numerator reduction to obtain `q = 1` and `IsDenomSolPoly p`.
  rw [hx_eq] at hsol
  obtain ⟨hq1, hden⟩ := (eq.isRatSol_div_iff hp0 hcop hqmon).mp hsol
  have hx_inv : x = (algebraMap k[X] (RatFunc k) p)⁻¹ := by
    rw [hx_eq, hq1, map_one, one_div]
  -- Step 3: nonconstancy forces `deg p ≥ 1`, and injectivity of `k[t] ↪ k(t)` gives uniqueness.
  have hpdeg : 1 ≤ p.natDegree := by
    by_contra hlt
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : p.natDegree = 0)
    exact hnc ⟨c⁻¹, by rw [hx_inv, ← hc, RatFunc.algebraMap_C, ← map_inv₀]⟩
  refine ⟨p, ⟨hp0, hpdeg, hx_inv, hden⟩, ?_⟩
  rintro p' ⟨_, _, hx_eq', _⟩
  rw [hx_inv] at hx_eq'
  exact (RatFunc.algebraMap_injective k (inv_inj.mp hx_eq')).symm

/-- Nonconstant rational solution denominator extraction without uniqueness bundling. -/
theorem exists_denom_of_isNonconstRatSol [CharZero k] {x : RatFunc k}
    (hx : eq.IsNonconstRatSol x) :
    ∃ p : Polynomial k, p ≠ 0 ∧ 1 ≤ p.natDegree ∧
      x = (algebraMap k[X] (RatFunc k) p)⁻¹ ∧ eq.IsDenomSolPoly p := by
  obtain ⟨p, hp, _⟩ := eq.existsUnique_denom_of_isNonconstRatSol hx
  exact ⟨p, hp⟩

/-- Scaling criterion: given a rational solution $x = 1 / p$ and $\alpha \in k^\times$, the
scaled rational function $\alpha x = 1 / (p / \alpha)$ is also a solution if and only if
$(\alpha^{n_3 - 1} - 1) A_3 + (\alpha^{n_2 - 1} - 1) A_2 p^{n_3 - n_2} +
(\alpha^{n_1 - 1} - 1) A_1 p^{n_3 - n_1} = 0$. -/
theorem scaled_isRatSol_iff {p : Polynomial k} (hp : p ≠ 0)
    (hsol : eq.IsRatSol (algebraMap k[X] (RatFunc k) p)⁻¹) {α : k} (hα : α ≠ 0) :
    eq.IsRatSol (RatFunc.C α * (algebraMap k[X] (RatFunc k) p)⁻¹) ↔
      (α ^ (eq.n₃ - 1) - 1) • eq.A₃ +
        (α ^ (eq.n₂ - 1) - 1) • (eq.A₂ * p ^ (eq.n₃ - eq.n₂)) +
        (α ^ (eq.n₁ - 1) - 1) • (eq.A₁ * p ^ (eq.n₃ - eq.n₁)) = 0 := by
  set q : Polynomial k := Polynomial.C α⁻¹ * p
  have hq0 : q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hα)) hp
  have hscaled : RatFunc.C α * (algebraMap k[X] (RatFunc k) p)⁻¹ =
      (algebraMap k[X] (RatFunc k) q)⁻¹ := by
    simp only [q, map_mul, RatFunc.algebraMap_C, mul_inv, map_inv₀, inv_inv]
  rw [hscaled, eq.isRatSol_inv_iff hq0, isDenomSolPoly_iff]
  have hsol_poly : p ^ (eq.n₃ - 2) * p.derivative + eq.A₃ + eq.A₂ * p ^ (eq.n₃ - eq.n₂) +
      eq.A₁ * p ^ (eq.n₃ - eq.n₁) = 0 := (eq.isRatSol_inv_iff hp).mp hsol
  -- Step 1: establish the scalar exponent identities for `m ∈ {n₃, n₂, n₁}`.
  have hmul (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ eq.n₃) :
      α⁻¹ ^ (eq.n₃ - 1) * (α ^ (m - 1) - 1) + α⁻¹ ^ (eq.n₃ - 1) = α⁻¹ ^ (eq.n₃ - m) := by
    have he : eq.n₃ - 1 = (eq.n₃ - m) + (m - 1) := by omega
    have hne : α ^ (eq.n₃ - 1) ≠ 0 := pow_ne_zero _ hα
    rw [inv_pow, inv_pow]
    conv_lhs => rw [he, pow_add]
    field_simp [hne]
    ring
  have hmul3 : α⁻¹ ^ (eq.n₃ - 1) * (α ^ (eq.n₃ - 1) - 1) + α⁻¹ ^ (eq.n₃ - 1) = 1 := by
    simpa using hmul eq.n₃ (by have := eq.four_le_n₃; omega) le_rfl
  have hmul2 := hmul eq.n₂ (by have := eq.three_le_n₂; omega) eq.hn₃.le
  have hmul1 := hmul eq.n₁ (by have := eq.two_le_n₁; omega) eq.n₁_lt_n₃.le
  -- Step 2: factor `IsDenomSolPoly q` into `α⁻¹ ^ (n₃ - 1)` times `IsDenomSolPoly p` plus the
  -- scaling combination.
  have hpow1 : Polynomial.C α⁻¹ ^ (eq.n₃ - 2) * Polynomial.C α⁻¹ =
      Polynomial.C (α⁻¹ ^ (eq.n₃ - 1)) := by
    have hn : eq.n₃ - 2 + 1 = eq.n₃ - 1 := by have := eq.four_le_n₃; omega
    rw [← map_pow, ← map_mul, ← pow_succ, hn]
  have h_eq :
      q ^ (eq.n₃ - 2) * q.derivative + eq.A₃ + eq.A₂ * q ^ (eq.n₃ - eq.n₂) +
          eq.A₁ * q ^ (eq.n₃ - eq.n₁) =
        Polynomial.C (α⁻¹ ^ (eq.n₃ - 1)) * (p ^ (eq.n₃ - 2) * p.derivative + eq.A₃ +
          eq.A₂ * p ^ (eq.n₃ - eq.n₂) + eq.A₁ * p ^ (eq.n₃ - eq.n₁)) +
          Polynomial.C (α⁻¹ ^ (eq.n₃ - 1)) *
            ((α ^ (eq.n₃ - 1) - 1) • eq.A₃ +
              (α ^ (eq.n₂ - 1) - 1) • (eq.A₂ * p ^ (eq.n₃ - eq.n₂)) +
              (α ^ (eq.n₁ - 1) - 1) • (eq.A₁ * p ^ (eq.n₃ - eq.n₁))) := by
    have hq_deriv : q.derivative = Polynomial.C α⁻¹ * p.derivative := by simp [q]
    simp only [q, hq_deriv, mul_pow, ← Polynomial.C_mul']
    calc
      Polynomial.C α⁻¹ ^ (eq.n₃ - 2) * p ^ (eq.n₃ - 2) * (Polynomial.C α⁻¹ * p.derivative) +
          eq.A₃ + eq.A₂ * (Polynomial.C α⁻¹ ^ (eq.n₃ - eq.n₂) * p ^ (eq.n₃ - eq.n₂)) +
          eq.A₁ * (Polynomial.C α⁻¹ ^ (eq.n₃ - eq.n₁) * p ^ (eq.n₃ - eq.n₁))
        = (Polynomial.C α⁻¹ ^ (eq.n₃ - 2) * Polynomial.C α⁻¹) * (p ^ (eq.n₃ - 2) * p.derivative) +
            eq.A₃ + eq.A₂ * (Polynomial.C (α⁻¹ ^ (eq.n₃ - eq.n₂)) * p ^ (eq.n₃ - eq.n₂)) +
            eq.A₁ * (Polynomial.C (α⁻¹ ^ (eq.n₃ - eq.n₁)) * p ^ (eq.n₃ - eq.n₁)) := by
          simp only [map_pow]
          ring
      _ = Polynomial.C (α⁻¹ ^ (eq.n₃ - 1)) * (p ^ (eq.n₃ - 2) * p.derivative) +
            Polynomial.C (α⁻¹ ^ (eq.n₃ - 1) * (α ^ (eq.n₃ - 1) - 1) + α⁻¹ ^ (eq.n₃ - 1)) *
              eq.A₃ +
            Polynomial.C (α⁻¹ ^ (eq.n₃ - 1) * (α ^ (eq.n₂ - 1) - 1) + α⁻¹ ^ (eq.n₃ - 1)) *
              (eq.A₂ * p ^ (eq.n₃ - eq.n₂)) +
            Polynomial.C (α⁻¹ ^ (eq.n₃ - 1) * (α ^ (eq.n₁ - 1) - 1) + α⁻¹ ^ (eq.n₃ - 1)) *
              (eq.A₁ * p ^ (eq.n₃ - eq.n₁)) := by
          rw [hpow1, hmul3, hmul2, hmul1, map_one, one_mul]
          ring
      _ = _ := by
          simp only [map_add, map_mul, map_pow]
          ring
  rw [h_eq, hsol_poly, mul_zero, zero_add]
  exact mul_eq_zero_iff_left (Polynomial.C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hα)))

private lemma set_monic_dvd_A₃_finite :
    {q : Polynomial k | q.Monic ∧ q ∣ eq.A₃}.Finite := by
  classical
  let s : Finset (Multiset (Polynomial k)) :=
    (UniqueFactorizationMonoid.normalizedFactors eq.A₃).powerset.toFinset
  refine (s.finite_toSet.image Multiset.prod).subset ?_
  intro q hq
  refine ⟨UniqueFactorizationMonoid.normalizedFactors q, ?_, ?_⟩
  · simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, s]
    exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hq.1.ne_zero eq.hA₃).mp hq.2
  · have hprod := Polynomial.leadingCoeff_mul_prod_normalizedFactors q
    simpa [hq.1.leadingCoeff] using hprod

private lemma finite_invRatSol_for_monic_denom (q : Polynomial k) :
    {x : RatFunc k | ∃ p : Polynomial k, p ≠ 0 ∧ x = (algebraMap k[X] (RatFunc k) p)⁻¹ ∧
      eq.IsRatSol x ∧ p * Polynomial.C p.leadingCoeff⁻¹ = q}.Finite := by
  classical
  by_cases hne : ∃ x : RatFunc k, ∃ p : Polynomial k, p ≠ 0 ∧
      x = (algebraMap k[X] (RatFunc k) p)⁻¹ ∧ eq.IsRatSol x ∧
      p * Polynomial.C p.leadingCoeff⁻¹ = q
  · rcases hne with ⟨x₀, p₀, hp₀0, hx₀_eq, hsol₀_x, hq₀⟩
    have hsol₀ : eq.IsRatSol (algebraMap k[X] (RatFunc k) p₀)⁻¹ := hx₀_eq ▸ hsol₀_x
    -- Step 1: build the nonzero scaling polynomial `Q` from the `t ^ a₃` coefficient.
    let Q : Polynomial k :=
      Polynomial.C eq.α₃ * (Polynomial.X ^ (eq.n₃ - 1) - 1) +
        Polynomial.C ((eq.A₂ * p₀ ^ (eq.n₃ - eq.n₂)).coeff eq.a₃) *
          (Polynomial.X ^ (eq.n₂ - 1) - 1) +
        Polynomial.C ((eq.A₁ * p₀ ^ (eq.n₃ - eq.n₁)).coeff eq.a₃) *
          (Polynomial.X ^ (eq.n₁ - 1) - 1)
    have hQ_ne : Q ≠ 0 := by
      have hn3 : 1 ≤ eq.n₃ - 1 := by have := eq.four_le_n₃; omega
      have hlt2 : eq.n₂ - 1 < eq.n₃ - 1 := by have := eq.hn₃; have := eq.three_le_n₂; omega
      have hlt1 : eq.n₁ - 1 < eq.n₃ - 1 := by have := eq.n₁_lt_n₃; have := eq.hn₁; omega
      intro hQ0
      have hc := congr_arg (fun f : Polynomial k ↦ f.coeff (eq.n₃ - 1)) hQ0
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_zero, ↓reduceIte,
        ite_eq_right (by omega : eq.n₃ - 1 ≠ eq.n₁ - 1),
        ite_eq_right (by omega : eq.n₃ - 1 ≠ eq.n₂ - 1),
        ite_eq_right (by omega : eq.n₃ - 1 ≠ 0), sub_zero, mul_one, mul_zero, add_zero] at hc
      exact eq.α₃_ne_zero hc
    -- Step 2: every solution in the fiber is `α * p₀⁻¹` for some root `α` of `Q`.
    let S : Finset (RatFunc k) :=
      Q.roots.toFinset.image fun α ↦ RatFunc.C α * (algebraMap k[X] (RatFunc k) p₀)⁻¹
    refine S.finite_toSet.subset ?_
    rintro x ⟨p, hp0, hx_eq, hsol_x, hqx⟩
    set α : k := p₀.leadingCoeff * p.leadingCoeff⁻¹
    have hα : α ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₀0)
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
    have hp_eq : p = Polynomial.C α⁻¹ * p₀ := by
      have hq_eq : p * Polynomial.C p.leadingCoeff⁻¹ = p₀ * Polynomial.C p₀.leadingCoeff⁻¹ :=
        hqx.trans hq₀.symm
      have hl1 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      calc
        p = (p * Polynomial.C p.leadingCoeff⁻¹) * Polynomial.C p.leadingCoeff := by
            rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hl1, map_one, mul_one]
        _ = (p₀ * Polynomial.C p₀.leadingCoeff⁻¹) * Polynomial.C p.leadingCoeff := by rw [hq_eq]
        _ = Polynomial.C α⁻¹ * p₀ := by
            rw [mul_assoc, ← map_mul, mul_comm p₀]
            congr 2
            simp [α, mul_comm]
    have hx_scaled : x = RatFunc.C α * (algebraMap k[X] (RatFunc k) p₀)⁻¹ := by
      rw [hx_eq, hp_eq, map_mul, RatFunc.algebraMap_C, mul_inv, map_inv₀, inv_inv]
    have hpoly := (eq.scaled_isRatSol_iff hp₀0 hsol₀ hα).mp (hx_scaled ▸ hsol_x)
    have hcoeff := congr_arg (fun f : Polynomial k ↦ f.coeff eq.a₃) hpoly
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_zero] at hcoeff
    have hroot : Q.IsRoot α := by
      simp only [Polynomial.IsRoot, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have ha3_lc : eq.A₃.coeff eq.a₃ = eq.α₃ := rfl
      rw [← ha3_lc]
      linear_combination hcoeff
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨α, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hroot), hx_scaled.symm⟩
  · have hempty : {x : RatFunc k | ∃ p : Polynomial k, p ≠ 0 ∧
        x = (algebraMap k[X] (RatFunc k) p)⁻¹ ∧ eq.IsRatSol x ∧
        p * Polynomial.C p.leadingCoeff⁻¹ = q} = ∅ := by
      ext x
      simpa using fun p hp0 hx hsol hq ↦ hne ⟨x, p, hp0, hx, hsol, hq⟩
    rw [hempty]
    exact Set.finite_empty

/-- In characteristic zero, the set of nonconstant rational solutions of `eq` is finite. -/
theorem finite_isNonconstRatSol [CharZero k] :
    {x : RatFunc k | eq.IsNonconstRatSol x}.Finite := by
  have hsub : {x : RatFunc k | eq.IsNonconstRatSol x} ⊆
      ⋃ q ∈ {q : Polynomial k | q.Monic ∧ q ∣ eq.A₃},
        {x : RatFunc k | ∃ p : Polynomial k, p ≠ 0 ∧ x = (algebraMap k[X] (RatFunc k) p)⁻¹ ∧
          eq.IsRatSol x ∧ p * Polynomial.C p.leadingCoeff⁻¹ = q} := by
    intro x hx
    obtain ⟨p, ⟨hp0, _, hx_eq, _⟩, _⟩ := eq.existsUnique_denom_of_isNonconstRatSol hx
    have hsol : eq.IsRatSol (algebraMap k[X] (RatFunc k) p)⁻¹ := hx_eq ▸ hx.1
    have hdvd_pow := eq.pow_dvd_A₃_of_isRatSol_inv hp0 hsol
    have hn32 : eq.n₃ - eq.n₂ ≠ 0 := by have := eq.hn₃; omega
    have hp_dvd : p ∣ eq.A₃ := (dvd_pow_self p hn32).trans hdvd_pow
    set q : Polynomial k := p * Polynomial.C p.leadingCoeff⁻¹
    have hq_mon : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
    have hq_dvd : q ∣ eq.A₃ := by
      refine dvd_trans ⟨Polynomial.C p.leadingCoeff, ?_⟩ hp_dvd
      rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0),
        map_one, mul_one]
    exact Set.mem_biUnion ⟨hq_mon, hq_dvd⟩ ⟨p, hp0, hx_eq, hx.1, rfl⟩
  exact ((set_monic_dvd_A₃_finite eq).biUnion fun q _ ↦
    finite_invRatSol_for_monic_denom eq q).subset hsub

/-- In characteristic zero, the set of all rational solutions of `eq` (including constant
solutions) is finite. -/
theorem finite_isRatSol [CharZero k] :
    {x : RatFunc k | eq.IsRatSol x}.Finite := by
  classical
  -- Step 1: every constant solution `c` is a root of the nonzero polynomial formed from the
  -- `t ^ a₃` coefficients of `A₃, A₂, A₁`.
  have hconst : {x : RatFunc k | eq.IsRatSol x ∧ ∃ c : k, x = RatFunc.C c}.Finite := by
    let P : Polynomial k :=
      Polynomial.C eq.α₃ * Polynomial.X ^ eq.n₃ +
        Polynomial.C (eq.A₂.coeff eq.a₃) * Polynomial.X ^ eq.n₂ +
        Polynomial.C (eq.A₁.coeff eq.a₃) * Polynomial.X ^ eq.n₁
    have hP_ne : P ≠ 0 := by
      have h13 : eq.n₁ < eq.n₃ := eq.n₁_lt_n₃
      have h23 : eq.n₂ < eq.n₃ := eq.hn₃
      intro h0
      have hc := congr_arg (fun f : Polynomial k ↦ f.coeff eq.n₃) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero, ↓reduceIte, ite_eq_right (by omega : eq.n₃ ≠ eq.n₁),
        ite_eq_right (by omega : eq.n₃ ≠ eq.n₂), mul_one, mul_zero, add_zero] at hc
      exact eq.α₃_ne_zero hc
    have hsub : {x : RatFunc k | eq.IsRatSol x ∧ ∃ c : k, x = RatFunc.C c} ⊆
        (P.roots.toFinset.image RatFunc.C : Finset (RatFunc k)) := by
      rintro x ⟨hsol, c, rfl⟩
      rw [isRatSol_iff, RatFunc.deriv_C] at hsol
      have hpoly_zero : eq.A₃ * Polynomial.C (c ^ eq.n₃) + eq.A₂ * Polynomial.C (c ^ eq.n₂) +
          eq.A₁ * Polynomial.C (c ^ eq.n₁) = 0 := by
        apply RatFunc.algebraMap_injective k
        simp only [map_zero, map_add, map_mul, RatFunc.algebraMap_C, map_pow]
        exact hsol.symm
      have hc_coeff := congr_arg (fun f : Polynomial k ↦ f.coeff eq.a₃) hpoly_zero
      simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_zero] at hc_coeff
      have hroot : P.IsRoot c := by
        simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have ha3_lc : eq.A₃.coeff eq.a₃ = eq.α₃ := rfl
        rw [← ha3_lc]
        linear_combination hc_coeff
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨c, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot), rfl⟩
    exact (P.roots.toFinset.image RatFunc.C).finite_toSet.subset hsub
  -- Step 2: decompose all rational solutions into constant and nonconstant solutions.
  have hunion : {x : RatFunc k | eq.IsRatSol x} ⊆
      {x : RatFunc k | eq.IsRatSol x ∧ ∃ c : k, x = RatFunc.C c} ∪
        {x : RatFunc k | eq.IsNonconstRatSol x} := by
    intro x hx
    by_cases hc : ∃ c : k, x = RatFunc.C c
    · exact Or.inl ⟨hx, hc⟩
    · exact Or.inr ⟨hx, hc⟩
  exact (hconst.union eq.finite_isNonconstRatSol).subset hunion

/- Over any field `k`, the equation $x' = -t^2 x^4 - t x^3 + x^2$ admits the nonconstant rational
solution $x = 1 / t$. -/
example (k : Type*) [Field k] :
    ∃ (E : ThreeTermAbelEquation k) (x : RatFunc k), E.IsNonconstRatSol x := by
  let E : ThreeTermAbelEquation k :=
    { n₁ := 2
      n₂ := 3
      n₃ := 4
      hn₁ := by omega
      hn₂ := by omega
      hn₃ := by omega
      A₁ := 1
      A₂ := -Polynomial.X
      A₃ := -Polynomial.X ^ 2
      hA₁ := one_ne_zero
      hA₂ := neg_ne_zero.mpr Polynomial.X_ne_zero
      hA₃ := neg_ne_zero.mpr (pow_ne_zero 2 Polynomial.X_ne_zero) }
  refine ⟨E, (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹, ?_, ?_⟩
  · rw [E.isRatSol_inv_iff Polynomial.X_ne_zero, isDenomSolPoly_iff]
    simp only [E, Polynomial.derivative_X, mul_one]
    ring
  · rintro ⟨c, hc⟩
    have hX : algebraMap k[X] (RatFunc k) Polynomial.X ≠ 0 :=
      RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
    have h1 : (algebraMap k[X] (RatFunc k) Polynomial.X) * RatFunc.C c = 1 := by
      rw [← hc, mul_inv_cancel₀ hX]
    have hpoly : Polynomial.X * Polynomial.C c = 1 := by
      apply RatFunc.algebraMap_injective k
      simpa only [map_mul, RatFunc.algebraMap_C, map_one] using h1
    have hdeg := congr_arg (fun f : Polynomial k ↦ f.coeff 0) hpoly
    simp at hdeg

end ThreeTermAbelEquation

end PaperLib.RatFunc
