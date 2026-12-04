module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Count

/-!
# Regularized and Dirichlet-Twisted Bernoulli Rational Functions for Sinnott Measures

In Sinnott's rational-function proof of the Ferrero–Washington $\mu = 0$ theorem (W. Sinnott,
*Invent. Math.* 75 (1984), 273–282, §4–§5, and S. Lang, *Cyclotomic Fields I and II*, GTM 121,
Ch. 4 §2–§3 and Ch. 16 §4), the $p$-adic $L$-function $L_p(s, \chi)$ is constructed via the
Mellin–Mazur transform of a $p$-adic measure on $\mathbb{Z}_p^\times$ whose generating rational
function is built from two integral polynomial families:

1. **Regularized Bernoulli rational polynomials** $(P_c(Z), G_c(Z))$ in $\mathbb{Z}[Z]$:
   $G_c(Z) = \sum_{j = 0}^{c - 1} Z^j$ and $P_c(Z) = \sum_{j = 0}^{c - 1} \sum_{i = 0}^{j - 1} Z^i$,
   representing $R_c(Z) = P_c(Z) / G_c(Z) = (Z - 1)^{-1} - c / (Z^c - 1)$, together with its
   $\mathbb{Z}_p^\times$-restriction $R_c(Z) - R_c(Z^p)$.
2. **Dirichlet-character twisted Bernoulli rational polynomials** $(P_\chi(Z), G_f(Z))$ in
   $\mathcal{O}[Z]$ for $\chi \neq 1$ modulo $f$, satisfying $(Z - 1) P_\chi(Z) = -F_\chi(Z)$,
   $P_\chi(Z) / G_f(Z) = F_\chi(Z) / (1 - Z^f)$, $P_\chi(1) = -f B_{1, \chi}$, and unconditional
   residue non-constancy over every residue field.

## Main declarations

* `Iwasawa.BernoulliRational.bernoulliGeomPoly`, `Iwasawa.BernoulliRational.bernoulliNumPoly`,
  `Iwasawa.BernoulliRational.bernoulliRatFunc`: regularized Bernoulli polynomials $(G_c, P_c)$ and
  their rational quotient $R_c(Z) = P_c(Z) / G_c(Z)$ in `RatFunc k`.
* `Iwasawa.BernoulliRational.mul_bernoulliGeomPoly`,
  `Iwasawa.BernoulliRational.mul_bernoulliNumPoly`,
  `Iwasawa.BernoulliRational.bernoulliRatFunc_eq_sub`: polynomial and partial-fraction identities.
* `Iwasawa.BernoulliRational.eval_one_bernoulliGeomPoly`,
  `Iwasawa.BernoulliRational.isUnit_eval_one_bernoulliGeomPoly_padicInt`,
  `Iwasawa.BernoulliRational.two_mul_eval_one_bernoulliNumPoly`,
  `Iwasawa.BernoulliRational.twelve_mul_bernoulliFirstMoment`,
  `Iwasawa.BernoulliRational.bernoulliFirstMoment_rat`: evaluations at $Z = 1$, $p$-adic unit
  regularity, and constant/first-derivative Mahler moments.
* `Iwasawa.BernoulliRational.bernoulliRatFunc_notMem_range_C`,
  `Iwasawa.BernoulliRational.isCoprime_map_bernoulliNumPoly_bernoulliGeomPoly`,
  `Iwasawa.BernoulliRational.bernoulliUnitNumPoly`,
  `Iwasawa.BernoulliRational.bernoulliUnitDenPoly`,
  `Iwasawa.BernoulliRational.bernoulliUnitRatFunc`,
  `Iwasawa.BernoulliRational.bernoulliUnitRatFunc_eq_sub_pow`,
  `Iwasawa.BernoulliRational.bernoulliUnitRatFunc_notMem_range_C`: unconditional non-constancy,
  Bézout coprimality, and characteristic-$p$ non-constancy of unit-restricted rational functions.
* `Iwasawa.BernoulliRational.dirichletCharPoly`, `Iwasawa.BernoulliRational.dirichletNumPoly`,
  `Iwasawa.BernoulliRational.mul_dirichletNumPoly_of_ne_one`,
  `Iwasawa.BernoulliRational.div_map_dirichletNumPoly_eq`,
  `Iwasawa.BernoulliRational.eval_one_dirichletNumPoly_eq_neg_mul_generalizedBernoulli_one`,
  `Iwasawa.BernoulliRational.map_dirichletNumPoly_ne_zero`,
  `Iwasawa.BernoulliRational.dirichletRatFunc_notMem_range_C`: Dirichlet-twisted rational
  polynomials, $B_{1, \chi}$ evaluation, and unconditional residue non-constancy.
* `Iwasawa.BernoulliRational.quadCharModThree`,
  `Iwasawa.BernoulliRational.witness_bernoulli_two_padicThree`,
  `Iwasawa.BernoulliRational.witness_bernoulli_three_padicTwo`,
  `Iwasawa.BernoulliRational.witness_quadCharModThree_ratFunc`,
  `Iwasawa.BernoulliRational.bernoulliRatFunc_one_mem_range_C`,
  `Iwasawa.BernoulliRational.sum_trivial_dirichletCharacter_modOne_ne_zero`: concrete witnesses and
  boundary sharpness at $c = 1$ and $\chi = 1 \pmod 1$.
-/

@[expose] public section

open scoped Polynomial

namespace Iwasawa.BernoulliRational

/-! ### 1. Regularized Bernoulli Rational Polynomials and Moments -/

section RegularizedBernoulli

/-- The geometric denominator polynomial `G_c(X) = ∑_{j < c} X ^ j` in `ℤ[X]` of the regularized
Bernoulli rational function `(X - 1)⁻¹ - c / (X ^ c - 1)`. -/
noncomputable def bernoulliGeomPoly (c : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range c, Polynomial.X ^ j

/-- The regularized numerator polynomial `P_c(X) = ∑_{j < c} ∑_{i < j} X ^ i` in `ℤ[X]` satisfying
`(X - 1) * P_c(X) = G_c(X) - c`. -/
noncomputable def bernoulliNumPoly (c : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range c, ∑ i ∈ Finset.range j, Polynomial.X ^ i

/-- The regularized Bernoulli rational function `R_c(X) = P_c(X) / G_c(X)` in `RatFunc k` over a
field `k`. -/
noncomputable def bernoulliRatFunc (k : Type*) [Field k] (c : ℕ) : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) ((bernoulliNumPoly c).map (Int.castRingHom k)) /
    algebraMap (Polynomial k) (RatFunc k) ((bernoulliGeomPoly c).map (Int.castRingHom k))

/-- At `c = 0`, `bernoulliGeomPoly 0 = 0`. -/
@[simp]
theorem bernoulliGeomPoly_zero : bernoulliGeomPoly 0 = 0 := by
  simp [bernoulliGeomPoly]

/-- At `c = 1`, `bernoulliGeomPoly 1 = 1`. -/
@[simp]
theorem bernoulliGeomPoly_one : bernoulliGeomPoly 1 = 1 := by
  simp [bernoulliGeomPoly]

/-- Step recursion `G_{c + 1}(X) = G_c(X) + X ^ c`. -/
theorem bernoulliGeomPoly_succ (c : ℕ) :
    bernoulliGeomPoly (c + 1) = bernoulliGeomPoly c + Polynomial.X ^ c :=
  Finset.sum_range_succ _ c

/-- At `c = 0`, `bernoulliNumPoly 0 = 0`. -/
@[simp]
theorem bernoulliNumPoly_zero : bernoulliNumPoly 0 = 0 := by
  simp [bernoulliNumPoly]

/-- Boundary vanishing `bernoulliNumPoly 1 = 0`. -/
@[simp]
theorem bernoulliNumPoly_one : bernoulliNumPoly 1 = 0 := by
  simp [bernoulliNumPoly]

/-- Step recursion `P_{c + 1}(X) = P_c(X) + G_c(X)`. -/
theorem bernoulliNumPoly_succ (c : ℕ) :
    bernoulliNumPoly (c + 1) = bernoulliNumPoly c + bernoulliGeomPoly c :=
  Finset.sum_range_succ _ c

/-- Exact coefficients of `bernoulliGeomPoly c`: `1` in degrees `< c` and `0` in degrees `≥ c`. -/
@[simp]
theorem coeff_bernoulliGeomPoly (c m : ℕ) :
    (bernoulliGeomPoly c).coeff m = if m < c then 1 else 0 := by
  rw [bernoulliGeomPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  by_cases hm : m < c
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      exact ite_eq_right (Ne.symm hjm)
    · intro hmem
      exact absurd (Finset.mem_range.mpr hm) hmem
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
    have hjc : j < c := Finset.mem_range.mp hj
    omega

/-- Exact coefficients of `bernoulliNumPoly c`: `c - m - 1` when `m + 1 < c`, and `0` otherwise. -/
@[simp]
theorem coeff_bernoulliNumPoly (c m : ℕ) :
    (bernoulliNumPoly c).coeff m = if m + 1 < c then (c : ℤ) - (m : ℤ) - 1 else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [bernoulliNumPoly_succ, Polynomial.coeff_add, ih, coeff_bernoulliGeomPoly]
    by_cases h1 : m + 1 < c
    · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]
      push_cast
      ring
    · by_cases h2 : m + 1 < c + 1
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]
        omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), add_zero]

/-- For `1 ≤ c`, the degree-`(c - 1)` coefficient of `bernoulliGeomPoly c` equals `1`. -/
theorem coeff_bernoulliGeomPoly_sub_one {c : ℕ} (hc : 1 ≤ c) :
    (bernoulliGeomPoly c).coeff (c - 1) = 1 := by
  rw [coeff_bernoulliGeomPoly, ite_eq_left (by omega)]

/-- Every coefficient of `bernoulliGeomPoly c` in degree `m ≥ c` vanishes. -/
theorem coeff_bernoulliGeomPoly_eq_zero_of_ge {c m : ℕ} (hm : c ≤ m) :
    (bernoulliGeomPoly c).coeff m = 0 := by
  rw [coeff_bernoulliGeomPoly, ite_eq_right (by omega)]

/-- For `1 ≤ c`, every coefficient of `bernoulliNumPoly c` in degree `m ≥ c - 1` vanishes. -/
theorem coeff_bernoulliNumPoly_eq_zero_of_ge {c m : ℕ} (hc : 1 ≤ c) (hm : c - 1 ≤ m) :
    (bernoulliNumPoly c).coeff m = 0 := by
  rw [coeff_bernoulliNumPoly, ite_eq_right (by omega)]

/-- For `2 ≤ c`, the top nonzero coefficient `(bernoulliNumPoly c).coeff (c - 2)` equals `1`. -/
theorem coeff_bernoulliNumPoly_sub_two {c : ℕ} (hc : 2 ≤ c) :
    (bernoulliNumPoly c).coeff (c - 2) = 1 := by
  rw [coeff_bernoulliNumPoly, ite_eq_left (by omega)]
  omega

/-- For `1 ≤ c`, the geometric polynomial `bernoulliGeomPoly c` is monic. -/
theorem monic_bernoulliGeomPoly {c : ℕ} (hc : 1 ≤ c) : (bernoulliGeomPoly c).Monic := by
  have hdeg : (bernoulliGeomPoly c).natDegree = c - 1 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦
        coeff_bernoulliGeomPoly_eq_zero_of_ge (by omega)
    · rw [coeff_bernoulliGeomPoly_sub_one hc]
      exact one_ne_zero
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_bernoulliGeomPoly_sub_one hc]

/-- Geometric telescoping identity `(X - 1) * G_c(X) = X ^ c - 1` in `ℤ[X]`. -/
theorem mul_bernoulliGeomPoly (c : ℕ) :
    (Polynomial.X - 1) * bernoulliGeomPoly c = Polynomial.X ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [bernoulliGeomPoly_succ, mul_add, ih, pow_succ]
    ring

/-- Geometric telescoping identity `(X - 1) * G_c(X) = X ^ c - 1` mapped over any commutative
ring `R`. -/
theorem mul_map_bernoulliGeomPoly {R : Type*} [CommRing R] (c : ℕ) :
    (Polynomial.X - 1) * (bernoulliGeomPoly c).map (Int.castRingHom R) = Polynomial.X ^ c - 1 := by
  simpa using congrArg (Polynomial.map (Int.castRingHom R)) (mul_bernoulliGeomPoly c)

/-- Double-sum telescoping identity `(X - 1) * P_c(X) = G_c(X) - c` in `ℤ[X]`. -/
theorem mul_bernoulliNumPoly (c : ℕ) :
    (Polynomial.X - 1) * bernoulliNumPoly c = bernoulliGeomPoly c - Polynomial.C (c : ℤ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [bernoulliNumPoly_succ, bernoulliGeomPoly_succ, mul_add, ih, mul_bernoulliGeomPoly]
    push_cast
    rw [Polynomial.C_add, Polynomial.C_1]
    ring

/-- Double-sum telescoping identity `(X - 1) * P_c(X) = G_c(X) - c` mapped over any commutative
ring `R`. -/
theorem mul_map_bernoulliNumPoly {R : Type*} [CommRing R] (c : ℕ) :
    (Polynomial.X - 1) * (bernoulliNumPoly c).map (Int.castRingHom R) =
      (bernoulliGeomPoly c).map (Int.castRingHom R) - Polynomial.C (c : R) := by
  simpa using congrArg (Polynomial.map (Int.castRingHom R)) (mul_bernoulliNumPoly c)

/-- For `1 ≤ c` and any field `k`, the mapped geometric polynomial `G_c(X)` in `k[X]` is nonzero. -/
theorem map_bernoulliGeomPoly_ne_zero (k : Type*) [Field k] {c : ℕ} (hc : 1 ≤ c) :
    (bernoulliGeomPoly c).map (Int.castRingHom k) ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff (c - 1)) hzero
  rw [Polynomial.coeff_map, coeff_bernoulliGeomPoly_sub_one hc, map_one,
    Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

private lemma ratFunc_X_sub_one_ne_zero (k : Type*) [Field k] :
    (RatFunc.X : RatFunc k) - 1 ≠ 0 := by
  have hpoly : (Polynomial.X - 1 : Polynomial k) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : k)
  simpa using (RatFunc.algebraMap_ne_zero hpoly)

/-- Partial-fraction identity `R_c(X) = (X - 1)⁻¹ - c / (X ^ c - 1)` in `RatFunc k` for `1 ≤ c`. -/
theorem bernoulliRatFunc_eq_sub (k : Type*) [Field k] {c : ℕ} (hc : 1 ≤ c) :
    bernoulliRatFunc k c =
      (RatFunc.X - 1)⁻¹ - RatFunc.C (c : k) / (RatFunc.X ^ c - 1) := by
  let P : RatFunc k :=
    algebraMap (Polynomial k) (RatFunc k) ((bernoulliNumPoly c).map (Int.castRingHom k))
  let G : RatFunc k :=
    algebraMap (Polynomial k) (RatFunc k) ((bernoulliGeomPoly c).map (Int.castRingHom k))
  have hG0 : G ≠ 0 := RatFunc.algebraMap_ne_zero (map_bernoulliGeomPoly_ne_zero k hc)
  have hX1 : (RatFunc.X : RatFunc k) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero k
  have hXG : (RatFunc.X - 1) * G = RatFunc.X ^ c - 1 := by
    simpa [G] using
      congrArg (algebraMap (Polynomial k) (RatFunc k)) (mul_map_bernoulliGeomPoly (R := k) c)
  have hXP : (RatFunc.X - 1) * P = G - RatFunc.C (c : k) := by
    simpa [P, G] using
      congrArg (algebraMap (Polynomial k) (RatFunc k)) (mul_map_bernoulliNumPoly (R := k) c)
  have h1 : G / ((RatFunc.X - 1) * G) = (RatFunc.X - 1)⁻¹ := by
    rw [mul_comm, div_mul_eq_div_div, div_self hG0, one_div]
  change P / G = (RatFunc.X - 1)⁻¹ - RatFunc.C (c : k) / (RatFunc.X ^ c - 1)
  calc
    P / G = ((RatFunc.X - 1) * P) / ((RatFunc.X - 1) * G) := (mul_div_mul_left P G hX1).symm
    _ = (G - RatFunc.C (c : k)) / ((RatFunc.X - 1) * G) := by rw [hXP]
    _ = G / ((RatFunc.X - 1) * G) - RatFunc.C (c : k) / ((RatFunc.X - 1) * G) := sub_div _ _ _
    _ = (RatFunc.X - 1)⁻¹ - RatFunc.C (c : k) / (RatFunc.X ^ c - 1) := by rw [h1, hXG]

/-- Explicit quotient form of the partial-fraction identity
`P_c(X) / G_c(X) = (X - 1)⁻¹ - c / (X ^ c - 1)` in `RatFunc k` for `1 ≤ c`. -/
theorem div_map_bernoulliGeomPoly_eq_sub (k : Type*) [Field k] {c : ℕ} (hc : 1 ≤ c) :
    algebraMap (Polynomial k) (RatFunc k) ((bernoulliNumPoly c).map (Int.castRingHom k)) /
        algebraMap (Polynomial k) (RatFunc k) ((bernoulliGeomPoly c).map (Int.castRingHom k)) =
      (RatFunc.X - 1)⁻¹ - RatFunc.C (c : k) / (RatFunc.X ^ c - 1) :=
  bernoulliRatFunc_eq_sub k hc

/-- Evaluation of `bernoulliGeomPoly c` at `1` equals `c`. -/
@[simp]
theorem eval_one_bernoulliGeomPoly (c : ℕ) : (bernoulliGeomPoly c).eval 1 = (c : ℤ) := by
  simp [bernoulliGeomPoly]

/-- Evaluation of the mapped geometric polynomial `G_c(X)` at `1` over any commutative ring `R`
equals `(c : R)`. -/
theorem eval_one_map_bernoulliGeomPoly {R : Type*} [CommRing R] (c : ℕ) :
    ((bernoulliGeomPoly c).map (Int.castRingHom R)).eval 1 = (c : R) := by
  simp

/-- `G_c(1)` in `ℤ_[p]` is a `p`-adic unit if and only if `¬ p ∣ c`. -/
theorem isUnit_eval_one_bernoulliGeomPoly_padicInt_iff {p c : ℕ} [Fact p.Prime] :
    IsUnit (((bernoulliGeomPoly c).map (Int.castRingHom ℤ_[p])).eval 1) ↔ ¬ p ∣ c := by
  rw [eval_one_map_bernoulliGeomPoly, ← not_iff_not, not_not, PadicInt.not_isUnit_iff,
    PadicInt.norm_natCast_lt_one_iff]

/-- Whenever `¬ p ∣ c`, the denominator evaluation `G_c(1) = c` is a unit in `ℤ_[p]`. -/
theorem isUnit_eval_one_bernoulliGeomPoly_padicInt {p c : ℕ} [Fact p.Prime] (hpc : ¬ p ∣ c) :
    IsUnit (((bernoulliGeomPoly c).map (Int.castRingHom ℤ_[p])).eval 1) :=
  isUnit_eval_one_bernoulliGeomPoly_padicInt_iff.mpr hpc

/-- Twice `P_c(1)` equals `c * (c - 1)`, encoding the regularized constant-term Mahler moment
`P_c(1) / G_c(1) = (c - 1) / 2 = (1 - c) B_1`. -/
theorem two_mul_eval_one_bernoulliNumPoly (c : ℕ) :
    2 * (bernoulliNumPoly c).eval 1 = (c : ℤ) * ((c : ℤ) - 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [bernoulliNumPoly_succ, Polynomial.eval_add, eval_one_bernoulliGeomPoly, mul_add, ih]
    push_cast
    ring

/-- Differentiating `(X - 1) * P_c(X) = G_c(X) - c` at `X = 1` identifies `G_c'(1) = P_c(1)`. -/
theorem eval_one_bernoulliGeomPoly_derivative_eq (c : ℕ) :
    (bernoulliGeomPoly c).derivative.eval 1 = (bernoulliNumPoly c).eval 1 := by
  have hev := congrArg (Polynomial.eval 1 ∘ Polynomial.derivative) (mul_bernoulliNumPoly c)
  simpa [Function.comp_apply, Polynomial.derivative_mul] using hev.symm

/-- Six times `P_c'(1)` equals `c * (c - 1) * (c - 2)`. -/
theorem six_mul_eval_one_bernoulliNumPoly_derivative (c : ℕ) :
    6 * (bernoulliNumPoly c).derivative.eval 1 =
      (c : ℤ) * ((c : ℤ) - 1) * ((c : ℤ) - 2) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [bernoulliNumPoly_succ, Polynomial.derivative_add, Polynomial.eval_add,
      eval_one_bernoulliGeomPoly_derivative_eq, mul_add, ih]
    have hnum := two_mul_eval_one_bernoulliNumPoly c
    push_cast
    linear_combination 3 * hnum

/-- Exact cleared-denominator first Mahler moment identity:
`12 * (P_c'(1) * c - P_c(1) * G_c'(1)) = c ^ 2 * (1 - c ^ 2)`, corresponding to the quotient-rule
derivative `R_c'(1) = (1 - c ^ 2) / 12 = (1 - c ^ 2) * B_2 / 2`. -/
theorem twelve_mul_bernoulliFirstMoment (c : ℕ) :
    12 * ((bernoulliNumPoly c).derivative.eval 1 * (c : ℤ) -
        (bernoulliNumPoly c).eval 1 * (bernoulliGeomPoly c).derivative.eval 1) =
      (c : ℤ) ^ 2 * (1 - (c : ℤ) ^ 2) := by
  rw [eval_one_bernoulliGeomPoly_derivative_eq]
  have hp := two_mul_eval_one_bernoulliNumPoly c
  have hdp := six_mul_eval_one_bernoulliNumPoly_derivative c
  linear_combination 2 * (c : ℤ) * hdp -
    3 * (2 * (bernoulliNumPoly c).eval 1 + (c : ℤ) * ((c : ℤ) - 1)) * hp

/-- Rational quotient-rule first Mahler moment identity for `1 ≤ c`:
`(P_c'(1) * G_c(1) - P_c(1) * G_c'(1)) / G_c(1) ^ 2 = (1 - c ^ 2) / 12` in `ℚ`. -/
theorem bernoulliFirstMoment_rat {c : ℕ} (hc : 1 ≤ c) :
    (((bernoulliNumPoly c).derivative.eval 1 * (bernoulliGeomPoly c).eval 1 -
        (bernoulliNumPoly c).eval 1 * (bernoulliGeomPoly c).derivative.eval 1 : ℤ) : ℚ) /
      (((bernoulliGeomPoly c).eval 1 : ℤ) : ℚ) ^ 2 = (1 - (c : ℚ) ^ 2) / 12 := by
  rw [eval_one_bernoulliGeomPoly]
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h12 :
      12 * ((((bernoulliNumPoly c).derivative.eval 1 * (c : ℤ) -
          (bernoulliNumPoly c).eval 1 * (bernoulliGeomPoly c).derivative.eval 1 : ℤ) : ℚ)) =
        (c : ℚ) ^ 2 * (1 - (c : ℚ) ^ 2) := by
    exact_mod_cast twelve_mul_bernoulliFirstMoment c
  field_simp [hc0]
  push_cast at h12 ⊢
  linarith

end RegularizedBernoulli

/-! ### 2. Unconditional Non-Constancy, Coprimality, and Unit Restriction -/

section UnitRestrictionAndNonConstancy

/-- Unconditionally over every field `k` and every `c ≥ 2`, the mapped numerator polynomial
`P_c(X)` in `k[X]` is nonzero. -/
theorem map_bernoulliNumPoly_ne_zero (k : Type*) [Field k] {c : ℕ} (hc : 2 ≤ c) :
    (bernoulliNumPoly c).map (Int.castRingHom k) ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff (c - 2)) hzero
  rw [Polynomial.coeff_map, coeff_bernoulliNumPoly_sub_two hc, map_one,
    Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- Unconditionally over every field `k` and every `c ≥ 2`, the regularized Bernoulli rational
function `bernoulliRatFunc k c` is non-constant (`∉ Set.range RatFunc.C`). -/
theorem bernoulliRatFunc_notMem_range_C (k : Type*) [Field k] {c : ℕ} (hc : 2 ≤ c) :
    bernoulliRatFunc k c ∉ Set.range (RatFunc.C (K := k)) := by
  rintro ⟨a, ha⟩
  set P : Polynomial k := (bernoulliNumPoly c).map (Int.castRingHom k)
  set G : Polynomial k := (bernoulliGeomPoly c).map (Int.castRingHom k)
  have hc1 : 1 ≤ c := by omega
  have hG0 : algebraMap (Polynomial k) (RatFunc k) G ≠ 0 :=
    RatFunc.algebraMap_ne_zero (map_bernoulliGeomPoly_ne_zero k hc1)
  rw [bernoulliRatFunc, eq_div_iff hG0, ← RatFunc.algebraMap_C a, ← map_mul] at ha
  have hPG : P = Polynomial.C a * G := (RatFunc.algebraMap_injective k ha).symm
  have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff (c - 1)) hPG
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    coeff_bernoulliNumPoly_eq_zero_of_ge hc1 le_rfl, coeff_bernoulliGeomPoly_sub_one hc1,
    map_zero, map_one, mul_one] at hcoeff
  subst hcoeff
  simp only [map_zero, zero_mul] at hPG
  exact map_bernoulliNumPoly_ne_zero k hc hPG

/-- Bézout coprimality of `(P_c(X), G_c(X))` in `k[X]` whenever `(c : k) ≠ 0`. -/
theorem isCoprime_map_bernoulliNumPoly_bernoulliGeomPoly {k : Type*} [Field k] {c : ℕ}
    (hc : (c : k) ≠ 0) :
    IsCoprime ((bernoulliNumPoly c).map (Int.castRingHom k))
      ((bernoulliGeomPoly c).map (Int.castRingHom k)) := by
  refine ⟨-Polynomial.C (c : k)⁻¹ * (Polynomial.X - 1), Polynomial.C (c : k)⁻¹, ?_⟩
  have hmul := mul_map_bernoulliNumPoly (R := k) c
  calc
    -Polynomial.C (c : k)⁻¹ * (Polynomial.X - 1) *
          (bernoulliNumPoly c).map (Int.castRingHom k) +
        Polynomial.C (c : k)⁻¹ * (bernoulliGeomPoly c).map (Int.castRingHom k)
      = Polynomial.C (c : k)⁻¹ *
          ((bernoulliGeomPoly c).map (Int.castRingHom k) -
            (Polynomial.X - 1) * (bernoulliNumPoly c).map (Int.castRingHom k)) := by ring
    _ = Polynomial.C (c : k)⁻¹ * Polynomial.C (c : k) := by rw [hmul, sub_sub_cancel]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

/-- Numerator polynomial `P_c(X) G_c(X ^ p) - P_c(X ^ p) G_c(X)` in `ℤ[X]` representing the
unit-restricted Bernoulli rational function `R_c(X) - R_c(X ^ p)`. -/
noncomputable def bernoulliUnitNumPoly (p c : ℕ) : Polynomial ℤ :=
  bernoulliNumPoly c * (bernoulliGeomPoly c).comp (Polynomial.X ^ p) -
    (bernoulliNumPoly c).comp (Polynomial.X ^ p) * bernoulliGeomPoly c

/-- Denominator polynomial `G_c(X) G_c(X ^ p)` in `ℤ[X]` representing the unit-restricted
Bernoulli rational function `R_c(X) - R_c(X ^ p)`. -/
noncomputable def bernoulliUnitDenPoly (p c : ℕ) : Polynomial ℤ :=
  bernoulliGeomPoly c * (bernoulliGeomPoly c).comp (Polynomial.X ^ p)

/-- The unit-restricted Bernoulli rational function `U_{p, c}(X) / D_{p, c}(X)` in `RatFunc k`. -/
noncomputable def bernoulliUnitRatFunc (k : Type*) [Field k] (p c : ℕ) : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) ((bernoulliUnitNumPoly p c).map (Int.castRingHom k)) /
    algebraMap (Polynomial k) (RatFunc k) ((bernoulliUnitDenPoly p c).map (Int.castRingHom k))

/-- Evaluating `bernoulliUnitDenPoly p c` at `X = 1` yields `c ^ 2`. -/
@[simp]
theorem eval_one_bernoulliUnitDenPoly (p c : ℕ) :
    (bernoulliUnitDenPoly p c).eval 1 = (c : ℤ) ^ 2 := by
  rw [bernoulliUnitDenPoly, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, eval_one_bernoulliGeomPoly, sq]

/-- Evaluating the mapped `bernoulliUnitDenPoly p c` at `X = 1` over any commutative ring `R`
yields `(c : R) ^ 2`. -/
theorem eval_one_map_bernoulliUnitDenPoly {R : Type*} [CommRing R] (p c : ℕ) :
    ((bernoulliUnitDenPoly p c).map (Int.castRingHom R)).eval 1 = (c : R) ^ 2 := by
  simp

/-- Evaluating `bernoulliUnitNumPoly p c` at `X = 1` yields `0`, reflecting the vanishing total
mass of the unit-restricted Bernoulli measure on `ℤ_pˣ`. -/
@[simp]
theorem eval_one_bernoulliUnitNumPoly (p c : ℕ) :
    (bernoulliUnitNumPoly p c).eval 1 = 0 := by
  rw [bernoulliUnitNumPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    mul_comm ((bernoulliNumPoly c).eval 1), sub_self]

/-- The evaluation of `bernoulliUnitDenPoly p c` at `1` in `ℤ_[p]` is a `p`-adic unit if and only
if `¬ p ∣ c`. -/
theorem isUnit_eval_one_bernoulliUnitDenPoly_padicInt_iff {p c : ℕ} [Fact p.Prime] :
    IsUnit (((bernoulliUnitDenPoly p c).map (Int.castRingHom ℤ_[p])).eval 1) ↔ ¬ p ∣ c := by
  rw [eval_one_map_bernoulliUnitDenPoly, sq, IsUnit.mul_iff, and_self,
    ← eval_one_map_bernoulliGeomPoly, isUnit_eval_one_bernoulliGeomPoly_padicInt_iff]

/-- Whenever `¬ p ∣ c`, the unit-restricted denominator `bernoulliUnitDenPoly p c` evaluates at
`X = 1` to a unit in `ℤ_[p]`. -/
theorem isUnit_eval_one_bernoulliUnitDenPoly_padicInt {p c : ℕ} [Fact p.Prime] (hpc : ¬ p ∣ c) :
    IsUnit (((bernoulliUnitDenPoly p c).map (Int.castRingHom ℤ_[p])).eval 1) :=
  isUnit_eval_one_bernoulliUnitDenPoly_padicInt_iff.mpr hpc

private lemma map_intCast_comp_X_pow_char (k : Type*) [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (Q : Polynomial ℤ) :
    (Q.comp (Polynomial.X ^ p)).map (Int.castRingHom k) = (Q.map (Int.castRingHom k)) ^ p := by
  have hhom : (frobenius k p).comp (Int.castRingHom k) = Int.castRingHom k :=
    RingHom.ext_int _ _
  calc
    (Q.comp (Polynomial.X ^ p)).map (Int.castRingHom k)
      = (Polynomial.expand ℤ p Q).map (Int.castRingHom k) := rfl
    _ = (Polynomial.expand ℤ p Q).map ((frobenius k p).comp (Int.castRingHom k)) := by rw [hhom]
    _ = ((Polynomial.expand ℤ p Q).map (Int.castRingHom k)).map (frobenius k p) := by
        rw [← Polynomial.map_map]
    _ = (Polynomial.expand k p (Q.map (Int.castRingHom k))).map (frobenius k p) := by
        rw [Polynomial.map_expand]
    _ = (Q.map (Int.castRingHom k)) ^ p := Polynomial.map_frobenius_expand p _

/-- For any non-constant rational function `r : RatFunc k` over a field `k` and any exponent
`n ≥ 2`, `r - r ^ n` is also non-constant (`∉ Set.range RatFunc.C`). -/
theorem ratFunc_sub_pow_notMem_range_C {k : Type*} [Field k] {r : RatFunc k}
    (hr : r ∉ Set.range (RatFunc.C (K := k))) {n : ℕ} (hn : 2 ≤ n) :
    r - r ^ n ∉ Set.range (RatFunc.C (K := k)) := by
  rintro ⟨a, ha⟩
  set u : Polynomial k := r.num
  set v : Polynomial k := r.denom
  have hv0 : v ≠ 0 := RatFunc.denom_ne_zero r
  have huv_div : algebraMap (Polynomial k) (RatFunc k) u /
      algebraMap (Polynomial k) (RatFunc k) v = r := RatFunc.num_div_denom r
  have hv_alg : algebraMap (Polynomial k) (RatFunc k) v ≠ 0 := RatFunc.algebraMap_ne_zero hv0
  have hvn_alg : algebraMap (Polynomial k) (RatFunc k) v ^ n ≠ 0 := pow_ne_zero n hv_alg
  have hclear : algebraMap (Polynomial k) (RatFunc k) (u * v ^ (n - 1) - u ^ n) =
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a * v ^ n) := by
    have hmul := congrArg (fun x : RatFunc k ↦ x * algebraMap (Polynomial k) (RatFunc k) v ^ n) ha
    have hv_split : algebraMap (Polynomial k) (RatFunc k) v ^ n =
        algebraMap (Polynomial k) (RatFunc k) v *
          algebraMap (Polynomial k) (RatFunc k) v ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    rw [← huv_div, div_pow, sub_mul, div_mul_cancel₀ _ hvn_alg] at hmul
    conv_rhs at hmul => rw [hv_split, ← mul_assoc, div_mul_cancel₀ _ hv_alg]
    rw [map_sub, map_mul, map_pow, map_pow, map_mul, map_pow, RatFunc.algebraMap_C]
    exact hmul.symm
  have hpoly : u * v ^ (n - 1) - u ^ n = Polynomial.C a * v ^ n :=
    RatFunc.algebraMap_injective k hclear
  have hdvd : v ∣ u ^ n := by
    have hun : u ^ n = u * v ^ (n - 1) - Polynomial.C a * v ^ n := by linear_combination -hpoly
    rw [hun]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) _)
      (dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) _)
  rcases (RatFunc.isCoprime_num_denom r).pow_left with ⟨x, y, hxy⟩
  change x * u ^ n + y * v = 1 at hxy
  rcases hdvd with ⟨q, hq⟩
  have hv_unit : IsUnit v :=
    isUnit_iff_exists_inv.mpr ⟨x * q + y, by linear_combination hxy - x * hq⟩
  have hv_eq_one : v = 1 := (RatFunc.monic_denom r).eq_one_of_isUnit hv_unit
  have hu_ne_zero : u ≠ 0 := by
    intro hu0
    exact hr ⟨0, by simp [← huv_div, hu0]⟩
  have hu_pos_deg : 0 < u.natDegree := by
    by_contra hdeg
    have hdeg0 : u.natDegree = 0 := by omega
    rcases Polynomial.natDegree_eq_zero.mp hdeg0 with ⟨b, hb⟩
    exact hr ⟨b, by rw [← huv_div, hv_eq_one, ← hb, map_one, div_one, RatFunc.algebraMap_C]⟩
  rw [hv_eq_one, one_pow, one_pow, mul_one, mul_one] at hpoly
  have hlc : u.leadingCoeff ^ n ≠ 0 :=
    pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hu_ne_zero)
  have hlt : u.natDegree < (u ^ n).natDegree := by
    rw [Polynomial.natDegree_pow' hlc]
    nlinarith
  have hdeg_eq := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_C, sub_eq_add_neg,
    Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt),
    Polynomial.natDegree_neg, Polynomial.natDegree_pow' hlc] at hdeg_eq
  nlinarith

/-- In characteristic `p` (`[Fact p.Prime]`), the reduced rational function
`bernoulliUnitRatFunc k p c` equals `bernoulliRatFunc k c - (bernoulliRatFunc k c) ^ p`. -/
theorem bernoulliUnitRatFunc_eq_sub_pow (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (c : ℕ) :
    bernoulliUnitRatFunc k p c = bernoulliRatFunc k c - (bernoulliRatFunc k c) ^ p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [bernoulliUnitRatFunc, bernoulliUnitNumPoly, bernoulliUnitDenPoly, bernoulliRatFunc,
      zero_pow hp0]
  · let P : Polynomial k := (bernoulliNumPoly c).map (Int.castRingHom k)
    let G : Polynomial k := (bernoulliGeomPoly c).map (Int.castRingHom k)
    have hP_comp : ((bernoulliNumPoly c).comp (Polynomial.X ^ p)).map (Int.castRingHom k) = P ^ p :=
      map_intCast_comp_X_pow_char k p (bernoulliNumPoly c)
    have hG_comp :
        ((bernoulliGeomPoly c).comp (Polynomial.X ^ p)).map (Int.castRingHom k) = G ^ p :=
      map_intCast_comp_X_pow_char k p (bernoulliGeomPoly c)
    have hG0 : algebraMap (Polynomial k) (RatFunc k) G ≠ 0 :=
      RatFunc.algebraMap_ne_zero (map_bernoulliGeomPoly_ne_zero k hc)
    have hGp0 : algebraMap (Polynomial k) (RatFunc k) G ^ p ≠ 0 := pow_ne_zero p hG0
    rw [bernoulliUnitRatFunc, bernoulliUnitNumPoly, bernoulliUnitDenPoly, bernoulliRatFunc,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      hP_comp, hG_comp]
    change algebraMap (Polynomial k) (RatFunc k) (P * G ^ p - P ^ p * G) /
        algebraMap (Polynomial k) (RatFunc k) (G * G ^ p) =
      algebraMap (Polynomial k) (RatFunc k) P / algebraMap (Polynomial k) (RatFunc k) G -
        (algebraMap (Polynomial k) (RatFunc k) P / algebraMap (Polynomial k) (RatFunc k) G) ^ p
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, div_pow, div_sub_div _ _ hG0 hGp0]
    ring

/-- In characteristic `p` (`[Fact p.Prime]`), for every `c ≥ 2`, the unit-restricted Bernoulli
rational function `bernoulliUnitRatFunc k p c` is non-constant (`∉ Set.range RatFunc.C`). -/
theorem bernoulliUnitRatFunc_notMem_range_C (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {c : ℕ} (hc : 2 ≤ c) :
    bernoulliUnitRatFunc k p c ∉ Set.range (RatFunc.C (K := k)) := by
  rw [bernoulliUnitRatFunc_eq_sub_pow]
  exact ratFunc_sub_pow_notMem_range_C (bernoulliRatFunc_notMem_range_C k hc)
    (Fact.out : p.Prime).two_le

end UnitRestrictionAndNonConstancy

/-! ### 3. Dirichlet-Character Twisted Bernoulli Rational Polynomials -/

section DirichletTwisted

/-- The Dirichlet character generating polynomial `F_χ(X) = ∑_{a < f} χ(a) X ^ a` in `O[X]`. -/
noncomputable def dirichletCharPoly {O : Type*} [CommRing O] {f : ℕ}
    (χ : DirichletCharacter O f) : Polynomial O :=
  ∑ a ∈ Finset.range f, Polynomial.C (χ a) * Polynomial.X ^ a

/-- The Dirichlet-twisted Bernoulli numerator polynomial
`P_χ(X) = - ∑_{a < f} χ(a) ∑_{i < a} X ^ i` in `O[X]`. -/
noncomputable def dirichletNumPoly {O : Type*} [CommRing O] {f : ℕ}
    (χ : DirichletCharacter O f) : Polynomial O :=
  -∑ a ∈ Finset.range f, Polynomial.C (χ a) * ∑ i ∈ Finset.range a, Polynomial.X ^ i

/-- Exact coefficients of `dirichletCharPoly χ`: `χ m` for `m < f`, and `0` for `m ≥ f`. -/
@[simp]
theorem coeff_dirichletCharPoly {O : Type*} [CommRing O] {f : ℕ} (χ : DirichletCharacter O f)
    (m : ℕ) :
    (dirichletCharPoly χ).coeff m = if m < f then χ m else 0 := by
  rw [dirichletCharPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  by_cases hm : m < f
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro a _ ham
      exact ite_eq_right (Ne.symm ham)
    · intro hmem
      exact absurd (Finset.mem_range.mpr hm) hmem
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun a ha ↦ ite_eq_right ?_
    have haf : a < f := Finset.mem_range.mp ha
    omega

/-- Every coefficient of `dirichletNumPoly χ` in degree `m` satisfying `f ≤ m + 1` vanishes (in
particular in all degrees `m ≥ f - 1`). -/
theorem coeff_dirichletNumPoly_eq_zero_of_le {O : Type*} [CommRing O] {f m : ℕ} (hm : f ≤ m + 1)
    (χ : DirichletCharacter O f) :
    (dirichletNumPoly χ).coeff m = 0 := by
  rw [dirichletNumPoly, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
  suffices hsum :
      (∑ a ∈ Finset.range f,
        (Polynomial.C (χ a) * ∑ i ∈ Finset.range a, Polynomial.X ^ i).coeff m) = 0 by
    rw [hsum, neg_zero]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  suffices hinner : (∑ i ∈ Finset.range a, (Polynomial.X ^ i : Polynomial O).coeff m) = 0 by
    rw [hinner, mul_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Polynomial.coeff_X_pow, ite_eq_right]
  have haf : a < f := Finset.mem_range.mp ha
  have hia : i < a := Finset.mem_range.mp hi
  omega

/-- Any nontrivial Dirichlet character `χ ≠ 1` modulo `f` (`[NeZero f]`) forces `2 ≤ f`. -/
theorem two_le_of_ne_one {O : Type*} [CommMonoidWithZero O] {f : ℕ} [NeZero f]
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) : 2 ≤ f := by
  have hf0 : f ≠ 0 := NeZero.ne f
  have hf1 : f ≠ 1 := fun hf1 ↦ hχ (χ.level_one' hf1)
  omega

private lemma mul_sum_range_X_pow {O : Type*} [CommRing O] (a : ℕ) :
    (Polynomial.X - 1 : Polynomial O) * (∑ i ∈ Finset.range a, Polynomial.X ^ i) =
      Polynomial.X ^ a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- General telescoping identity before character-sum cancellation:
`(X - 1) * P_χ(X) = C (∑_{a < f} χ(a)) - F_χ(X)`. -/
theorem mul_dirichletNumPoly_eq {O : Type*} [CommRing O] {f : ℕ} (χ : DirichletCharacter O f) :
    (Polynomial.X - 1) * dirichletNumPoly χ =
      Polynomial.C (∑ a ∈ Finset.range f, χ a) - dirichletCharPoly χ := by
  rw [dirichletNumPoly, dirichletCharPoly, mul_neg, Finset.mul_sum]
  have hterm :
      ∀ a ∈ Finset.range f,
        (Polynomial.X - 1) * (Polynomial.C (χ a) * ∑ i ∈ Finset.range a, Polynomial.X ^ i) =
          Polynomial.C (χ a) * Polynomial.X ^ a - Polynomial.C (χ a) := by
    intro a _
    calc
      (Polynomial.X - 1) * (Polynomial.C (χ a) * ∑ i ∈ Finset.range a, Polynomial.X ^ i)
        = Polynomial.C (χ a) * ((Polynomial.X - 1) * ∑ i ∈ Finset.range a, Polynomial.X ^ i) := by
          ring
      _ = Polynomial.C (χ a) * (Polynomial.X ^ a - 1) := by rw [mul_sum_range_X_pow]
      _ = Polynomial.C (χ a) * Polynomial.X ^ a - Polynomial.C (χ a) := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum Polynomial.C]
  ring

/-- Orthogonality of a nontrivial Dirichlet character `χ ≠ 1` summed over `Finset.range f`. -/
theorem sum_range_eq_zero_of_ne_one {O : Type*} [CommRing O] [IsDomain O] {f : ℕ} [NeZero f]
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) :
    ∑ a ∈ Finset.range f, χ a = 0 := by
  rw [← ZMod.sum_val_eq_sum_range (fun a ↦ χ a)]
  simpa using MulChar.sum_eq_zero_of_ne_one hχ

/-- Pole-cancellation identity for a nontrivial Dirichlet character `χ ≠ 1`:
`(X - 1) * dirichletNumPoly χ = - dirichletCharPoly χ` in `O[X]`. -/
theorem mul_dirichletNumPoly_of_ne_one {O : Type*} [CommRing O] [IsDomain O] {f : ℕ} [NeZero f]
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) :
    (Polynomial.X - 1) * dirichletNumPoly χ = -dirichletCharPoly χ := by
  rw [mul_dirichletNumPoly_eq, sum_range_eq_zero_of_ne_one hχ, map_zero, zero_sub]

/-- Rational-function identity in `RatFunc K` for `χ ≠ 1` along any ring homomorphism
`φ : O →+* K`: `P_χ(X) / G_f(X) = F_χ(X) / (1 - X ^ f)`. -/
theorem div_map_dirichletNumPoly_eq {O K : Type*} [CommRing O] [IsDomain O] [Field K] {f : ℕ}
    [NeZero f] {χ : DirichletCharacter O f} (hχ : χ ≠ 1) (φ : O →+* K) :
    algebraMap (Polynomial K) (RatFunc K) ((dirichletNumPoly χ).map φ) /
        algebraMap (Polynomial K) (RatFunc K) ((bernoulliGeomPoly f).map (Int.castRingHom K)) =
      algebraMap (Polynomial K) (RatFunc K) ((dirichletCharPoly χ).map φ) /
        (1 - RatFunc.X ^ f) := by
  set P : Polynomial K := (dirichletNumPoly χ).map φ
  set F : Polynomial K := (dirichletCharPoly χ).map φ
  set G : Polynomial K := (bernoulliGeomPoly f).map (Int.castRingHom K)
  have hX1 : (RatFunc.X : RatFunc K) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero K
  have hXG : 1 - (RatFunc.X : RatFunc K) ^ f =
      -((RatFunc.X - 1) * algebraMap (Polynomial K) (RatFunc K) G) := by
    have h' : (RatFunc.X - 1) * algebraMap (Polynomial K) (RatFunc K) G = RatFunc.X ^ f - 1 := by
      simpa [G] using
        congrArg (algebraMap (Polynomial K) (RatFunc K)) (mul_map_bernoulliGeomPoly (R := K) f)
    linear_combination h'
  have hXF : algebraMap (Polynomial K) (RatFunc K) F =
      -((RatFunc.X - 1) * algebraMap (Polynomial K) (RatFunc K) P) := by
    have h' : (RatFunc.X - 1) * algebraMap (Polynomial K) (RatFunc K) P =
        -algebraMap (Polynomial K) (RatFunc K) F := by
      simpa [Function.comp_apply, P, F] using
        congrArg (algebraMap (Polynomial K) (RatFunc K) ∘ Polynomial.map φ)
          (mul_dirichletNumPoly_of_ne_one hχ)
    linear_combination h'
  rw [hXG, hXF, neg_div_neg_eq, mul_div_mul_left _ _ hX1]

/-- Evaluating `dirichletNumPoly χ` at `X = 1` gives `- ∑_{a < f} χ(a) * a`. -/
@[simp]
theorem eval_one_dirichletNumPoly {O : Type*} [CommRing O] {f : ℕ} (χ : DirichletCharacter O f) :
    (dirichletNumPoly χ).eval 1 = -∑ a ∈ Finset.range f, χ a * (a : O) := by
  simp only [dirichletNumPoly, ← Polynomial.coe_evalRingHom, map_neg, map_sum, map_mul, map_pow]
  simp

/-- Connection to the generalized first Bernoulli number (`L(0, χ) = -B_{1, χ}`): for `χ ≠ 1` over
an integral domain `ℚ`-algebra `O`, `(dirichletNumPoly χ).eval 1 = - (f * B_{1, χ})`. -/
theorem eval_one_dirichletNumPoly_eq_neg_mul_generalizedBernoulli_one {O : Type*} [CommRing O]
    [IsDomain O] [Algebra ℚ O] {f : ℕ} [NeZero f] {χ : DirichletCharacter O f} (hχ : χ ≠ 1) :
    (dirichletNumPoly χ).eval 1 = -((f : O) * χ.generalizedBernoulli 1) := by
  rw [eval_one_dirichletNumPoly,
    DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hχ,
    ← ZMod.sum_val_eq_sum_range (fun a ↦ χ a * (a : O))]
  simp

/-- Unconditional residue non-vanishing of `dirichletCharPoly χ`: for any nontrivial character
`χ ≠ 1` over a commutative ring `O` and any ring homomorphism `φ : O →+* k` into a field `k`,
`(dirichletCharPoly χ).map φ ≠ 0`. -/
theorem map_dirichletCharPoly_ne_zero {O k : Type*} [CommRing O] [Field k] {f : ℕ}
    [NeZero f] {χ : DirichletCharacter O f} (hχ : χ ≠ 1) (φ : O →+* k) :
    (dirichletCharPoly χ).map φ ≠ 0 := by
  have hf2 : 2 ≤ f := two_le_of_ne_one hχ
  intro hzero
  have hc := congrArg (fun p : Polynomial k ↦ p.coeff 1) hzero
  rw [Polynomial.coeff_map, coeff_dirichletCharPoly, ite_eq_left (by omega), Nat.cast_one,
    map_one, map_one, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

/-- Unconditional residue non-vanishing of `dirichletNumPoly χ`: for any nontrivial character
`χ ≠ 1` over a domain `O` and any ring homomorphism `φ : O →+* k` into a field `k`,
`(dirichletNumPoly χ).map φ ≠ 0`. -/
theorem map_dirichletNumPoly_ne_zero {O k : Type*} [CommRing O] [IsDomain O] [Field k] {f : ℕ}
    [NeZero f] {χ : DirichletCharacter O f} (hχ : χ ≠ 1) (φ : O →+* k) :
    (dirichletNumPoly χ).map φ ≠ 0 := by
  intro hzero
  have hmul := congrArg (Polynomial.map φ) (mul_dirichletNumPoly_of_ne_one hχ)
  rw [Polynomial.map_mul, hzero, mul_zero, Polynomial.map_neg, eq_comm, neg_eq_zero] at hmul
  exact map_dirichletCharPoly_ne_zero hχ φ hmul

/-- Unconditional residue non-constancy: for any nontrivial Dirichlet character `χ ≠ 1` modulo `f`
over an integral domain `O` and any ring homomorphism `φ : O →+* k` into ANY field `k` (including
when `char k` divides `f`), `P_χ(X) / G_f(X) ∉ Set.range RatFunc.C`. -/
theorem dirichletRatFunc_notMem_range_C {O k : Type*} [CommRing O] [IsDomain O] [Field k] {f : ℕ}
    [NeZero f] {χ : DirichletCharacter O f} (hχ : χ ≠ 1) (φ : O →+* k) :
    algebraMap (Polynomial k) (RatFunc k) ((dirichletNumPoly χ).map φ) /
        algebraMap (Polynomial k) (RatFunc k) ((bernoulliGeomPoly f).map (Int.castRingHom k)) ∉
      Set.range (RatFunc.C (K := k)) := by
  rintro ⟨a, ha⟩
  have hf2 : 2 ≤ f := two_le_of_ne_one hχ
  have hf1 : 1 ≤ f := by omega
  set P : Polynomial k := (dirichletNumPoly χ).map φ
  set G : Polynomial k := (bernoulliGeomPoly f).map (Int.castRingHom k)
  have hG0 : algebraMap (Polynomial k) (RatFunc k) G ≠ 0 :=
    RatFunc.algebraMap_ne_zero (map_bernoulliGeomPoly_ne_zero k hf1)
  rw [eq_div_iff hG0, ← RatFunc.algebraMap_C a, ← map_mul] at ha
  have hPG : P = Polynomial.C a * G := (RatFunc.algebraMap_injective k ha).symm
  have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff (f - 1)) hPG
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    coeff_dirichletNumPoly_eq_zero_of_le (by omega) χ, coeff_bernoulliGeomPoly_sub_one hf1,
    map_zero, map_one, mul_one] at hcoeff
  subst hcoeff
  simp only [map_zero, zero_mul] at hPG
  exact map_dirichletNumPoly_ne_zero hχ φ hPG

end DirichletTwisted

/-! ### 4. Concrete Non-Vacuity Witnesses and Boundary Sharpness -/

section WitnessesAndSharpness

/-- The unique nontrivial quadratic Dirichlet character modulo `3` with values in `ℤ`, sending
`0 ↦ 0`, `1 ↦ 1`, and `2 ↦ -1`. -/
def quadCharModThree : DirichletCharacter ℤ 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' a ha := by
    fin_cases a
    · rfl
    · exact absurd isUnit_one ha
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨2, by decide⟩) ha

/-- Evaluation `quadCharModThree 0 = 0`. -/
@[simp]
theorem quadCharModThree_zero : quadCharModThree 0 = 0 :=
  rfl

/-- Evaluation `quadCharModThree 1 = 1`. -/
@[simp]
theorem quadCharModThree_one : quadCharModThree 1 = 1 :=
  rfl

/-- Evaluation `quadCharModThree 2 = -1`. -/
@[simp]
theorem quadCharModThree_two : quadCharModThree 2 = -1 :=
  rfl

/-- `quadCharModThree` is nontrivial (`quadCharModThree ≠ 1`). -/
theorem quadCharModThree_ne_one : quadCharModThree ≠ 1 := by
  intro h
  have h2 := congrArg (fun χ : DirichletCharacter ℤ 3 ↦ χ 2) h
  have hu : IsUnit (2 : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
  rw [quadCharModThree_two, MulChar.one_apply hu] at h2
  omega

/-- Explicit polynomial `F_{χ_3}(X) = X - X ^ 2` in `ℤ[X]`. -/
theorem dirichletCharPoly_quadCharModThree :
    dirichletCharPoly quadCharModThree = Polynomial.X - Polynomial.X ^ 2 := by
  rw [dirichletCharPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, quadCharModThree_zero, map_zero, zero_mul, zero_add, Nat.cast_one,
    map_one, pow_one, one_mul, Nat.cast_ofNat, quadCharModThree_two, map_neg, neg_mul]
  ring

/-- Explicit twisted numerator `P_{χ_3}(X) = X` in `ℤ[X]`. -/
theorem dirichletNumPoly_quadCharModThree :
    dirichletNumPoly quadCharModThree = Polynomial.X := by
  rw [dirichletNumPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.cast_one, map_one,
    pow_zero, one_mul, Nat.cast_ofNat, quadCharModThree_two, map_neg, Finset.sum_range_succ,
    pow_one]
  ring

/-- Concrete non-vacuity witness at `(c = 2, p = 3)`: `G_2(X) = 1 + X`, `P_2(X) = 1`, `3`-adic
unit denominator at `X = 1`, coprimality over `𝔽_3`, and non-constancy of both `R_2` and
`R_2(X) - R_2(X ^ 3)` in `RatFunc (ZMod 3)`. -/
theorem witness_bernoulli_two_padicThree :
    bernoulliGeomPoly 2 = 1 + Polynomial.X ∧
      bernoulliNumPoly 2 = 1 ∧
      IsUnit (((bernoulliGeomPoly 2).map (Int.castRingHom ℤ_[3])).eval 1) ∧
      IsUnit (((bernoulliUnitDenPoly 3 2).map (Int.castRingHom ℤ_[3])).eval 1) ∧
      IsCoprime ((bernoulliNumPoly 2).map (Int.castRingHom (ZMod 3)))
        ((bernoulliGeomPoly 2).map (Int.castRingHom (ZMod 3))) ∧
      bernoulliRatFunc (ZMod 3) 2 ∉ Set.range (RatFunc.C (K := ZMod 3)) ∧
      bernoulliUnitRatFunc (ZMod 3) 3 2 ∉ Set.range (RatFunc.C (K := ZMod 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bernoulliGeomPoly_succ, bernoulliGeomPoly_one, pow_one]
  · rw [bernoulliNumPoly_succ, bernoulliNumPoly_one, zero_add, bernoulliGeomPoly_one]
  · exact isUnit_eval_one_bernoulliGeomPoly_padicInt (by decide)
  · exact isUnit_eval_one_bernoulliUnitDenPoly_padicInt (by decide)
  · exact isCoprime_map_bernoulliNumPoly_bernoulliGeomPoly (by decide)
  · exact bernoulliRatFunc_notMem_range_C (ZMod 3) (by decide)
  · exact bernoulliUnitRatFunc_notMem_range_C (ZMod 3) 3 (by decide)

/-- Concrete non-vacuity witness at `(c = 3, p = 2)`: `G_3(X) = 1 + X + X ^ 2`, `P_3(X) = 2 + X`,
`2`-adic unit denominator at `X = 1`, coprimality over `𝔽_2`, and non-constancy of both `R_3` and
`R_3(X) - R_3(X ^ 2)` in `RatFunc (ZMod 2)`. -/
theorem witness_bernoulli_three_padicTwo :
    bernoulliGeomPoly 3 = 1 + Polynomial.X + Polynomial.X ^ 2 ∧
      bernoulliNumPoly 3 = 2 + Polynomial.X ∧
      IsUnit (((bernoulliGeomPoly 3).map (Int.castRingHom ℤ_[2])).eval 1) ∧
      IsUnit (((bernoulliUnitDenPoly 2 3).map (Int.castRingHom ℤ_[2])).eval 1) ∧
      IsCoprime ((bernoulliNumPoly 3).map (Int.castRingHom (ZMod 2)))
        ((bernoulliGeomPoly 3).map (Int.castRingHom (ZMod 2))) ∧
      bernoulliRatFunc (ZMod 2) 3 ∉ Set.range (RatFunc.C (K := ZMod 2)) ∧
      bernoulliUnitRatFunc (ZMod 2) 2 3 ∉ Set.range (RatFunc.C (K := ZMod 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bernoulliGeomPoly_succ, bernoulliGeomPoly_succ, bernoulliGeomPoly_one, pow_one]
  · rw [bernoulliNumPoly_succ, bernoulliNumPoly_succ, bernoulliNumPoly_one, zero_add,
      bernoulliGeomPoly_one, bernoulliGeomPoly_succ, bernoulliGeomPoly_one, pow_one]
    ring
  · exact isUnit_eval_one_bernoulliGeomPoly_padicInt (by decide)
  · exact isUnit_eval_one_bernoulliUnitDenPoly_padicInt (by decide)
  · exact isCoprime_map_bernoulliNumPoly_bernoulliGeomPoly (by decide)
  · exact bernoulliRatFunc_notMem_range_C (ZMod 2) (by decide)
  · exact bernoulliUnitRatFunc_notMem_range_C (ZMod 2) 2 (by decide)

/-- Concrete non-vacuity witness for `quadCharModThree`: residue non-constancy over both `ZMod 2`
(coprime to modulus `3`) and `ZMod 3` (dividing modulus `3`), together with the exact generalized
Bernoulli value `B_{1, χ_3} = -1 / 3` in `ℚ`. -/
theorem witness_quadCharModThree_ratFunc :
    (dirichletNumPoly quadCharModThree).map (Int.castRingHom (ZMod 2)) ≠ 0 ∧
      (dirichletNumPoly quadCharModThree).map (Int.castRingHom (ZMod 3)) ≠ 0 ∧
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
          ((dirichletNumPoly quadCharModThree).map (Int.castRingHom (ZMod 2))) /
        algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
          ((bernoulliGeomPoly 3).map (Int.castRingHom (ZMod 2))) ∉
          Set.range (RatFunc.C (K := ZMod 2)) ∧
      algebraMap (Polynomial (ZMod 3)) (RatFunc (ZMod 3))
          ((dirichletNumPoly quadCharModThree).map (Int.castRingHom (ZMod 3))) /
        algebraMap (Polynomial (ZMod 3)) (RatFunc (ZMod 3))
          ((bernoulliGeomPoly 3).map (Int.castRingHom (ZMod 3))) ∉
          Set.range (RatFunc.C (K := ZMod 3)) ∧
      DirichletCharacter.generalizedBernoulli
        (quadCharModThree.ringHomComp (Int.castRingHom ℚ)) 1 = -1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact map_dirichletNumPoly_ne_zero quadCharModThree_ne_one (Int.castRingHom (ZMod 2))
  · exact map_dirichletNumPoly_ne_zero quadCharModThree_ne_one (Int.castRingHom (ZMod 3))
  · exact dirichletRatFunc_notMem_range_C quadCharModThree_ne_one (Int.castRingHom (ZMod 2))
  · exact dirichletRatFunc_notMem_range_C quadCharModThree_ne_one (Int.castRingHom (ZMod 3))
  · set χℚ : DirichletCharacter ℚ 3 := quadCharModThree.ringHomComp (Int.castRingHom ℚ)
    have hχℚ : χℚ ≠ 1 :=
      (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr quadCharModThree_ne_one
    have hev := eval_one_dirichletNumPoly_eq_neg_mul_generalizedBernoulli_one hχℚ
    rw [eval_one_dirichletNumPoly, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hev
    simp [χℚ] at hev
    linarith

/-- Boundary sharpness at `c = 1`: `bernoulliRatFunc k 1 = 0`. -/
@[simp]
theorem bernoulliRatFunc_one (k : Type*) [Field k] : bernoulliRatFunc k 1 = 0 := by
  simp [bernoulliRatFunc]

/-- Boundary sharpness at `c = 1`: `bernoulliRatFunc k 1 = 0 ∈ Set.range RatFunc.C`, confirming
that the hypothesis `2 ≤ c` in `bernoulliRatFunc_notMem_range_C` cannot be relaxed to `1 ≤ c`. -/
theorem bernoulliRatFunc_one_mem_range_C (k : Type*) [Field k] :
    bernoulliRatFunc k 1 ∈ Set.range (RatFunc.C (K := k)) :=
  ⟨0, by simp⟩

/-- Boundary sharpness at `χ = 1` modulo `1`: the character sum over `ZMod 1` equals `1`. -/
theorem sum_trivial_dirichletCharacter_modOne :
    ∑ x : ZMod 1, (1 : DirichletCharacter ℤ 1) x = 1 := by
  rw [Fintype.sum_subsingleton _ 0, Subsingleton.elim (0 : ZMod 1) 1, map_one]

/-- Boundary sharpness at `χ = 1` modulo `1`: `∑ x : ZMod 1, (1 : DirichletCharacter ℤ 1) x ≠ 0`,
so orthogonality cancellation at `X = 1` fails when `χ = 1`. -/
theorem sum_trivial_dirichletCharacter_modOne_ne_zero :
    ∑ x : ZMod 1, (1 : DirichletCharacter ℤ 1) x ≠ 0 := by
  rw [sum_trivial_dirichletCharacter_modOne]
  exact one_ne_zero

/-- For the trivial character modulo `1`, `dirichletCharPoly 1 = 1`. -/
@[simp]
theorem dirichletCharPoly_one_modOne : dirichletCharPoly (1 : DirichletCharacter ℤ 1) = 1 := by
  rw [dirichletCharPoly, Finset.sum_range_one, pow_zero, mul_one,
    Subsingleton.elim ((0 : ℕ) : ZMod 1) 1, map_one, map_one]

/-- For the trivial character modulo `1`, `dirichletNumPoly 1 = 0`. -/
@[simp]
theorem dirichletNumPoly_one_modOne : dirichletNumPoly (1 : DirichletCharacter ℤ 1) = 0 := by
  simp [dirichletNumPoly]

/-- Boundary sharpness at `χ = 1` modulo `1`: `X - 1` does not divide `dirichletCharPoly 1 = 1` in
`ℤ[X]`, so `1 / (1 - X)` retains its simple pole at `X = 1`. -/
theorem not_X_sub_one_dvd_dirichletCharPoly_one_modOne :
    ¬ (Polynomial.X - 1 : Polynomial ℤ) ∣ dirichletCharPoly (1 : DirichletCharacter ℤ 1) := by
  rw [dirichletCharPoly_one_modOne]
  rintro ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval 1) hq
  simp at hev

/-- Boundary sharpness at `χ = 1` modulo `1`: `(X - 1) * dirichletNumPoly 1 ≠ -dirichletCharPoly 1`,
showing that `hχ : χ ≠ 1` in `mul_dirichletNumPoly_of_ne_one` is strictly necessary. -/
theorem mul_dirichletNumPoly_ne_neg_dirichletCharPoly_one_modOne :
    (Polynomial.X - 1) * dirichletNumPoly (1 : DirichletCharacter ℤ 1) ≠
      -dirichletCharPoly (1 : DirichletCharacter ℤ 1) := by
  rw [dirichletNumPoly_one_modOne, dirichletCharPoly_one_modOne, mul_zero]
  intro h
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  simp at hc

end WitnessesAndSharpness

end Iwasawa.BernoulliRational
