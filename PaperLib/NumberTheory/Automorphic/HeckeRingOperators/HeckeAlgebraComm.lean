/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commutative Hecke Operator Algebras, Fourier Series Action, and Formal Euler Products

This module develops the algebraic theory of Hecke operators, prime-power Chebyshev recurrences,
explicit actions on formal `q`-expansion Fourier series, normalized eigenform coefficient recovery,
and formal Euler-product identities, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Bivariate Hecke–Chebyshev polynomials (`heckePoly`)**: recurrence `U_0 = 1`, `U_1 = x`,
   `U_{r+2} = x U_{r+1} - y U_r`, ramified power specialization `y = 0`, commutation preservation,
   prime-power multiplication `U_a U_b = ∑_{j=0}^{min(a,b)} y^j U_{a+b-2j}`, Satake-parameter sum,
   univariate polynomial realization `heckeChebyshevPoly`, finite Euler-factor clearing, and the
   exact infinite local power-series identity `(1 - x X + y X^2) * ∑ U_r X^r = 1`.
2. **Abstract Hecke operator families (`HeckeOperatorFamily A k N`)**: for positive weight `k : ℕ+`
   (`k ≥ 1`, so `(k : ℕ) - 1` is exact non-truncating subtraction), operators `T_n` and diamond
   operators `⟨d⟩` satisfying `T_1 = 1`, coprime multiplicativity, unramified prime-power recursion
   (`p ∤ N`), and ramified power law (`p ∣ N`). Proves that pairwise commutation of prime Hecke and
   diamond operators implies full commutativity `T_m T_n = T_n T_m` for all `m, n ≥ 1` (and on the
   coprime-to-`N` subalgebra), prime-factorization product decomposition, and the general divisor
   multiplication formula `T_m T_n = ∑_{d ∣ gcd(m, n)} d^{k-1} ⟨d⟩ T_{mn/d^2}`.
3. **Explicit formal `q`-expansion action (`heckeFourierOp`)**: for `k : ℕ+`, `(T_n a)(m) =
   ∑_{d ∣ gcd(m, n)} χ(d) d^{k-1} a(m n / d^2)` on `ℕ → R`, proved unconditionally to satisfy
   `T_1 = 1`, coprime multiplicativity, prime-power recursion, ramified power law, full
   commutativity, and to instantiate `HeckeOperatorFamily (Module.End R (ℕ → R)) k N`.
4. **Eigenforms, reconstruction, and formal Euler products**: proves `a(n) = λ_n a(1)` (hence
   `a(n) = λ_n`, coprime multiplicativity, and prime-power recursion when `a(1) = 1`), converse
   eigenform reconstruction `eigenCoeffFromPrimes`, smooth-bounded Euler-product truncation for
   general multiplicative weights and complex Dirichlet series `L(f, s) = ∑ a(n) n^{-s}`, and
   exact local `PowerSeries` Euler factors.
5. **Closed `0`-binder realizations and sharp counterexamples**: weight-12 Ramanujan `τ` values at
   `p = 2, 3, 5`, weight-2 level-11 newform Euler factors and ramification, weight-2 `χ_{-4}`
   Dirichlet twist, level-6 ramified prime-power operators, plus counterexamples for non-coprime
   `m = n = 2`, non-normalized `a(1) = 0`, and mismatched weight `k' ≠ 12`.

## Main definitions

* `heckePoly`, `heckeChebyshevPoly`, `HeckeOperatorFamily`, `heckeFourierFun`, `heckeFourierOp`,
  `heckeFourierFamily`, `IsHeckeEigenform`, `eigenCoeffFromPrimes`, `smoothBounded`.

## Main results

* `heckePoly_mul_heckePoly`, `heckePoly_satake`, `heckePoly_euler_trunc`,
  `heckePoly_powerSeries_mul`, `HeckeOperatorFamily.op_prime_pow_eq_heckePoly`,
  `HeckeOperatorFamily.commute_op`, `HeckeOperatorFamily.commute_op_of_coprime`,
  `HeckeOperatorFamily.op_eq_prod_primeFactors`, `HeckeOperatorFamily.op_mul_eq_sum_divisors`,
  `heckeFourierOp_mul_coprime`, `heckeFourierOp_prime_pow_succ_succ`,
  `heckeFourierOp_commute`, `IsHeckeEigenform.coeff_eq_mul_one`,
  `IsHeckeEigenform.mul_coprime`, `IsHeckeEigenform.prime_pow_succ_succ`,
  `isHeckeEigenform_eigenCoeffFromPrimes`, `eulerProduct_smoothBounded`,
  `eulerProduct_complex_dirichlet`, `localEulerFactor_powerSeries_mul`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan **11**, Iwanami Shoten & Princeton University Press (1971), Chapter 3, §§3.1–3.5.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Chapter 5, §§5.2–5.3, ISBN 0-387-23229-X.
* T. Miyake, *Modular Forms*, Springer Monographs in Mathematics, Springer (1989), §4.5,
  ISBN 978-3-540-29592-1.

## Tags

Hecke algebra, Hecke operators, diamond operators, Fourier expansion, eigenform, Euler product,
Chebyshev recurrence, modular forms
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.HeckeRingOperators

/-! ### 1. Bivariate Hecke–Chebyshev Recurrence Polynomials -/

section HeckeChebyshev

/-- **Bivariate Hecke–Chebyshev recurrence** over a ring `A`:
`U_0(x, y) = 1`, `U_1(x, y) = x`, `U_{r+2}(x, y) = x U_{r+1}(x, y) - y U_r(x, y)`. -/
@[expose] def heckePoly {A : Type*} [Ring A] : ℕ → A → A → A
  | 0, _, _ => 1
  | 1, x, _ => x
  | r + 2, x, y => x * heckePoly (r + 1) x y - y * heckePoly r x y

/-- Base value `heckePoly 0 x y = 1`. -/
@[simp] theorem heckePoly_zero {A : Type*} [Ring A] (x y : A) : heckePoly 0 x y = 1 := rfl

/-- Linear value `heckePoly 1 x y = x`. -/
@[simp] theorem heckePoly_one {A : Type*} [Ring A] (x y : A) : heckePoly 1 x y = x := rfl

/-- Degree-2 value `heckePoly 2 x y = x * x - y`. -/
theorem heckePoly_two {A : Type*} [Ring A] (x y : A) : heckePoly 2 x y = x * x - y := by
  simp [heckePoly]

/-- Two-step recurrence for `heckePoly`. -/
theorem heckePoly_succ_succ {A : Type*} [Ring A] (r : ℕ) (x y : A) :
    heckePoly (r + 2) x y = x * heckePoly (r + 1) x y - y * heckePoly r x y := rfl

/-- Rearranged recurrence `x * U_{r + 1}(x, y) = U_{r + 2}(x, y) + y * U_r(x, y)`. -/
theorem mul_heckePoly_succ {A : Type*} [Ring A] (r : ℕ) (x y : A) :
    x * heckePoly (r + 1) x y = heckePoly (r + 2) x y + y * heckePoly r x y := by
  rw [heckePoly_succ_succ, sub_add_cancel]

/-- Ramified specialization: when `y = 0`, `heckePoly r x 0 = x ^ r`. -/
@[simp] theorem heckePoly_zero_right {A : Type*} [Ring A] (r : ℕ) (x : A) :
    heckePoly r x 0 = x ^ r := by
  induction r using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp | 1 => simp
    | m + 2 => rw [heckePoly_succ_succ, zero_mul, sub_zero, ih (m + 1) (by omega), ← pow_succ']

/-- Any ring homomorphism preserves `heckePoly`. -/
theorem map_heckePoly {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (r : ℕ) (x y : A) :
    f (heckePoly r x y) = heckePoly r (f x) (f y) := by
  induction r using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp | 1 => simp
    | m + 2 => simp only [heckePoly_succ_succ, map_sub, map_mul, ih (m + 1) (by omega),
        ih m (by omega)]

/-- Any element `z` commuting with both `x` and `y` commutes with every `heckePoly r x y`. -/
theorem commute_heckePoly {A : Type*} [Ring A] {x y z : A}
    (hzx : Commute z x) (hzy : Commute z y) (r : ℕ) : Commute z (heckePoly r x y) := by
  induction r using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => exact Commute.one_right z | 1 => exact hzx
    | m + 2 => rw [heckePoly_succ_succ]
               exact (hzx.mul_right (ih (m + 1) (by omega))).sub_right
                 (hzy.mul_right (ih m (by omega)))

/-- If `x` and `y` commute, all values `heckePoly a x y` and `heckePoly b x y` commute. -/
theorem commute_heckePoly_heckePoly {A : Type*} [Ring A] {x y : A}
    (hxy : Commute x y) (a b : ℕ) :
    Commute (heckePoly a x y) (heckePoly b x y) :=
  commute_heckePoly (commute_heckePoly (Commute.refl x) hxy a).symm
    (commute_heckePoly hxy.symm (Commute.refl y) a).symm b

/-- **Univariate polynomial realization** `P_r(X; y) ∈ R[X]` of the Hecke–Chebyshev recurrence. -/
@[expose] noncomputable def heckeChebyshevPoly {R : Type*} [CommRing R] (r : ℕ) (y : R) :
    Polynomial R :=
  heckePoly r Polynomial.X (Polynomial.C y)

/-- Evaluating `heckeChebyshevPoly r y` at `x` recovers `heckePoly r x y`. -/
theorem eval_heckeChebyshevPoly {R : Type*} [CommRing R] (r : ℕ) (x y : R) :
    (heckeChebyshevPoly r y).eval x = heckePoly r x y := by
  rw [heckeChebyshevPoly, ← Polynomial.coe_evalRingHom, map_heckePoly]; simp

/-- **Prime-power Hecke multiplication identity**: whenever `x` and `y` commute in a ring `A`,
`U_a(x, y) * U_b(x, y) = ∑_{j = 0}^{min(a, b)} y^j U_{a + b - 2 j}(x, y)`. -/
theorem heckePoly_mul_heckePoly {A : Type*} [Ring A] {x y : A} (hxy : Commute x y) :
    ∀ a b : ℕ, heckePoly a x y * heckePoly b x y =
      ∑ j ∈ Finset.range (min a b + 1), y ^ j * heckePoly (a + b - 2 * j) x y := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b
    match a with
    | 0 => simp
    | 1 =>
      match b with
      | 0 => simp
      | b' + 1 =>
        rw [min_eq_left (Nat.succ_le_succ (Nat.zero_le b')), Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [heckePoly_one, pow_zero, one_mul, pow_one, mul_zero, Nat.sub_zero, mul_one]
        rw [show 1 + (b' + 1) = b' + 2 by omega, show b' + 2 - 2 = b' by omega, mul_heckePoly_succ]
    | a' + 2 =>
      rw [heckePoly_succ_succ, sub_mul, mul_assoc, ih (a' + 1) (by omega) b,
        mul_assoc, ih a' (by omega) b, Finset.mul_sum, Finset.mul_sum]
      have hcomm : ∀ j, x * (y ^ j * heckePoly (a' + 1 + b - 2 * j) x y) =
          y ^ j * (x * heckePoly (a' + 1 + b - 2 * j) x y) :=
        fun j ↦ by rw [← mul_assoc, (hxy.pow_right j).eq, mul_assoc]
      have hsub : ∀ j, y * (y ^ j * heckePoly (a' + b - 2 * j) x y) =
          y ^ (j + 1) * heckePoly (a' + b - 2 * j) x y := fun j ↦ by rw [← mul_assoc, ← pow_succ']
      simp_rw [hcomm, hsub]
      have hcancel : ∀ n : ℕ, (∀ j < n, 2 * j ≤ a' + b) →
          (∑ j ∈ Finset.range n, y ^ j * (x * heckePoly (a' + 1 + b - 2 * j) x y)) -
            (∑ j ∈ Finset.range n, y ^ (j + 1) * heckePoly (a' + b - 2 * j) x y) =
          ∑ j ∈ Finset.range n, y ^ j * heckePoly (a' + 2 + b - 2 * j) x y := fun n hn ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle := hn j (Finset.mem_range.mp hj)
        rw [show a' + 1 + b - 2 * j = (a' + b - 2 * j) + 1 by omega, mul_heckePoly_succ, mul_add,
          ← mul_assoc, ← pow_succ, add_sub_cancel_right,
          show (a' + b - 2 * j) + 2 = a' + 2 + b - 2 * j by omega]
      by_cases hba : b ≤ a'
      · rw [min_eq_right hba, min_eq_right (by omega : b ≤ a' + 1),
          min_eq_right (by omega : b ≤ a' + 2)]
        exact hcancel (b + 1) (fun j hj ↦ by omega)
      · by_cases hba1 : b = a' + 1
        · subst hba1
          rw [min_eq_left (Nat.le_succ a'), min_self, min_eq_right (Nat.le_succ _),
            Finset.sum_range_succ (n := a' + 1), Finset.sum_range_succ (n := a' + 1),
            add_sub_right_comm, hcancel (a' + 1) (fun j hj ↦ by omega)]
          congr 1; rw [show a' + 1 + (a' + 1) - 2 * (a' + 1) = 0 by omega,
            show a' + 2 + (a' + 1) - 2 * (a' + 1) = 1 by omega, heckePoly_zero, mul_one,
            heckePoly_one]
        · rw [min_eq_left (by omega : a' ≤ b), min_eq_left (by omega : a' + 1 ≤ b),
            min_eq_left (by omega : a' + 2 ≤ b)]
          rw [Finset.sum_range_succ (f := fun j ↦ y ^ j * (x * heckePoly (a' + 1 + b - 2 * j) x y))
            (a' + 1), add_sub_right_comm, hcancel (a' + 1) (fun j hj ↦ by omega),
            show a' + 1 + b - 2 * (a' + 1) = (a' + 2 + b - 2 * (a' + 2)) + 1 by omega,
            mul_heckePoly_succ, mul_add, ← mul_assoc, ← pow_succ,
            show (a' + 2 + b - 2 * (a' + 2)) + 2 = a' + 2 + b - 2 * (a' + 1) by omega]
          symm
          rw [Finset.sum_range_succ (n := a' + 2), Finset.sum_range_succ (n := a' + 1), add_assoc]

/-- **Satake-parameter closed form**: over any commutative ring `R`,
`heckePoly r (u + v) (u * v) = ∑_{j = 0}^r u^j v^{r - j}`. -/
theorem heckePoly_satake {R : Type*} [CommRing R] (r : ℕ) (u v : R) :
    heckePoly r (u + v) (u * v) = ∑ j ∈ Finset.range (r + 1), u ^ j * v ^ (r - j) := by
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => rw [heckePoly_one, Finset.sum_range_succ, Finset.sum_range_one]; simp [add_comm]
    | m + 2 =>
      rw [heckePoly_succ_succ, ih (m + 1) (by omega), ih m (by omega), add_mul,
        show u * ∑ j ∈ Finset.range (m + 2), u ^ j * v ^ (m + 1 - j) =
            (∑ j ∈ Finset.range (m + 1), u ^ (j + 1) * v ^ (m + 1 - j)) + u ^ (m + 2) by
          rw [Finset.mul_sum, Finset.sum_range_succ]
          simp only [Nat.sub_self, pow_zero, mul_one, ← pow_succ']
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← pow_succ'],
        show v * ∑ j ∈ Finset.range (m + 2), u ^ j * v ^ (m + 1 - j) =
            v ^ (m + 2) + u * v * ∑ j ∈ Finset.range (m + 1), u ^ j * v ^ (m - j) by
          rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul, Nat.sub_zero,
            Nat.succ_sub_succ_eq_sub, mul_add, ← pow_succ', Finset.mul_sum, add_comm (v ^ (m + 2))]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring,
        Finset.sum_range_succ (n := m + 2), Finset.sum_range_succ' _ (m + 1)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one, Nat.succ_sub_succ_eq_sub]
      ring

/-- **Exact finite Euler-factor clearing identity** for `heckePoly`. -/
theorem heckePoly_euler_trunc {R : Type*} [CommRing R] (E : ℕ) (x y z : R) :
    (1 - x * z + y * z ^ 2) * (∑ r ∈ Finset.range (E + 1), heckePoly r x y * z ^ r) =
      1 - heckePoly (E + 1) x y * z ^ (E + 1) + y * heckePoly E x y * z ^ (E + 2) := by
  induction E with
  | zero =>
    simp only [Finset.sum_range_one, heckePoly_zero, pow_zero, mul_one, zero_add,
      heckePoly_one, pow_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, heckePoly_succ_succ n x y]; ring

/-- **Exact infinite formal power-series Euler factor** in `PowerSeries R`:
`(1 - x X + y X^2) * ∑_{r ≥ 0} U_r(x, y) X^r = 1`. -/
theorem heckePoly_powerSeries_mul {R : Type*} [CommRing R] (x y : R) :
    (1 - PowerSeries.C x * PowerSeries.X + PowerSeries.C y * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun r ↦ heckePoly r x y) = 1 := by
  ext n
  have h1 : (1 - PowerSeries.C x * PowerSeries.X + PowerSeries.C y * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun r ↦ heckePoly r x y) =
      PowerSeries.mk (fun r ↦ heckePoly r x y) -
        PowerSeries.C x * (PowerSeries.X * PowerSeries.mk (fun r ↦ heckePoly r x y)) +
        PowerSeries.C y * (PowerSeries.X * (PowerSeries.X *
          PowerSeries.mk (fun r ↦ heckePoly r x y))) := by ring
  rw [h1]
  match n with
  | 0 => simp [map_add, map_sub, PowerSeries.coeff_zero_X_mul]
  | 1 => simp [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  | m + 2 =>
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, ↓reduceIte, heckePoly_succ_succ]; ring

end HeckeChebyshev

/-! ### 2. Abstract Hecke Operator Families and Full Commutativity -/

section AbstractHeckeFamily

/-- **Abstract Hecke operator family** of positive weight `k : ℕ+` (`k ≥ 1`, so `(k : ℕ) - 1` is
exact non-truncating subtraction) and level `N` inside an associative ring `A`, recording `T_n =
op n` and diamond operators `⟨d⟩ = diamond d` satisfying `T_1 = 1`, coprime multiplicativity,
unramified prime-power recursion (`p ∤ N`), and ramified power law (`p ∣ N`). -/
structure HeckeOperatorFamily (A : Type*) [Ring A] (k : ℕ+) (N : ℕ) where
  /-- The `n`-th Hecke operator `T_n`. -/
  op : ℕ → A
  /-- The `d`-th diamond operator `⟨d⟩`. -/
  diamond : ℕ → A
  /-- Normalization `T_1 = 1`. -/
  op_one : op 1 = 1
  /-- Coprime multiplicativity `T_{m n} = T_m T_n` whenever `Nat.Coprime m n`. -/
  op_mul_coprime : ∀ {m n : ℕ}, Nat.Coprime m n → op (m * n) = op m * op n
  /-- Unramified prime-power recurrence (`p ∤ N`):
  `T_{p^{r+2}} = T_p T_{p^{r+1}} - p^{k - 1} ⟨p⟩ T_{p^r}`. -/
  op_prime_pow_succ_succ : ∀ {p : ℕ}, p.Prime → ¬ p ∣ N → ∀ r : ℕ,
    op (p ^ (r + 2)) =
      op p * op (p ^ (r + 1)) - (p : A) ^ ((k : ℕ) - 1) * diamond p * op (p ^ r)
  /-- Ramified prime-power law (`p ∣ N`): `T_{p^r} = T_p^r`. -/
  op_prime_pow_ramified : ∀ {p : ℕ}, p.Prime → p ∣ N → ∀ r : ℕ, op (p ^ r) = op p ^ r

private theorem nat_pos_coprime_rec {Q P : ℕ → Prop} (h1 : P 1)
    (hpp : ∀ p r, p.Prime → Q p → 0 < r → P (p ^ r))
    (hmul : ∀ a b, 0 < a → 0 < b → Nat.Coprime a b → P a → P b → P (a * b)) :
    ∀ n, 0 < n → (∀ p ∈ n.primeFactors, Q p) → P n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hQ; by_cases hn1 : n = 1; · exact hn1 ▸ h1
    have hp := Nat.minFac_prime hn1; let p := n.minFac; let e := n.factorization p
    have he := Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hn) (Nat.minFac_dvd n)
    have hpe := Nat.ordProj_dvd n p; let n' := n / p ^ e
    rw [← Nat.mul_div_cancel' hpe]
    exact hmul (p ^ e) n' (pow_pos hp.pos e) (Nat.div_pos (Nat.le_of_dvd hn hpe) (pow_pos hp.pos e))
      ((Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left e)
      (hpp p e hp (hQ p (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, Nat.ne_of_gt hn⟩)) he)
      (ih n' (Nat.div_lt_self hn (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt he)))
        (Nat.div_pos (Nat.le_of_dvd hn hpe) (pow_pos hp.pos e)) fun q hq ↦ hQ q <|
          Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
            (Nat.mem_primeFactors.mp hq).2.1.trans (Nat.div_dvd_of_dvd hpe), Nat.ne_of_gt hn⟩)

private theorem sum_divisors_mul_coprime {M : Type*} [AddCommMonoid M] {a b : ℕ}
    (hab : Nat.Coprime a b) (f : ℕ → M) :
    ∑ d ∈ (a * b).divisors, f d = ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors, f (d₁ * d₂) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * p.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hp1).1 (Nat.mem_divisors.mp hp2).1,
      mul_ne_zero (Nat.mem_divisors.mp hp1).2 (Nat.mem_divisors.mp hp2).2⟩
  · rcases Finset.mem_product.mp hp₁ with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2a, h2b⟩
    have hd1a := (Nat.mem_divisors.mp h1a).1; have hd1b := (Nat.mem_divisors.mp h1b).1
    have hd2a := (Nat.mem_divisors.mp h2a).1; have hd2b := (Nat.mem_divisors.mp h2b).1
    exact Prod.ext
      (by have h := congrArg (fun x ↦ Nat.gcd x a) heq
          rwa [(hab.coprime_dvd_right hd1b).symm.gcd_mul_right_cancel,
            (hab.coprime_dvd_right hd2b).symm.gcd_mul_right_cancel,
            Nat.gcd_eq_left hd1a, Nat.gcd_eq_left hd2a] at h)
      (by have h := congrArg (fun x ↦ Nat.gcd x b) heq
          rwa [(hab.coprime_dvd_left hd1a).gcd_mul_left_cancel,
            (hab.coprime_dvd_left hd2a).gcd_mul_left_cancel,
            Nat.gcd_eq_left hd1b, Nat.gcd_eq_left hd2b] at h)
  · rcases Nat.mem_divisors.mp hd with ⟨hdab, hab0⟩
    refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, left_ne_zero_of_mul hab0⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, right_ne_zero_of_mul hab0⟩⟩,
      by rw [← Nat.Coprime.gcd_mul d hab, Nat.gcd_eq_left hdab]⟩

namespace HeckeOperatorFamily

variable {A : Type*} [Ring A] {k : ℕ+} {N : ℕ}

/-- Every unramified prime-power Hecke operator `T_{p^r}` (`p ∤ N`) equals `heckePoly`. -/
theorem op_prime_pow_eq_heckePoly (H : HeckeOperatorFamily A k N) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) (r : ℕ) :
    H.op (p ^ r) = heckePoly r (H.op p) ((p : A) ^ ((k : ℕ) - 1) * H.diamond p) := by
  induction r using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp [H.op_one] | 1 => simp
    | m + 2 => rw [H.op_prime_pow_succ_succ hp hpN m, heckePoly_succ_succ,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Same-prime multiplication formula for unramified primes `p ∤ N`. -/
theorem op_prime_pow_mul_coprime (H : HeckeOperatorFamily A k N) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) (hcomm : Commute (H.op p) (H.diamond p)) (a b : ℕ) :
    H.op (p ^ a) * H.op (p ^ b) =
      ∑ j ∈ Finset.range (min a b + 1),
        ((p : A) ^ ((k : ℕ) - 1) * H.diamond p) ^ j * H.op (p ^ (a + b - 2 * j)) := by
  have hxy : Commute (H.op p) ((p : A) ^ ((k : ℕ) - 1) * H.diamond p) :=
    ((Nat.commute_cast (H.op p) p).pow_right ((k : ℕ) - 1)).mul_right hcomm
  rw [H.op_prime_pow_eq_heckePoly hp hpN a, H.op_prime_pow_eq_heckePoly hp hpN b,
    heckePoly_mul_heckePoly hxy]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [H.op_prime_pow_eq_heckePoly hp hpN]

/-- Same-prime multiplication formula for ramified primes `p ∣ N`: `T_{p^a} T_{p^b} = T_{p^{a+b}}`.
-/
theorem op_prime_pow_mul_ramified (H : HeckeOperatorFamily A k N) {p : ℕ}
    (hp : p.Prime) (hpN : p ∣ N) (a b : ℕ) :
    H.op (p ^ a) * H.op (p ^ b) = H.op (p ^ (a + b)) := by
  rw [H.op_prime_pow_ramified hp hpN a, H.op_prime_pow_ramified hp hpN b,
    H.op_prime_pow_ramified hp hpN (a + b), pow_add]

/-- Any element `z : A` commuting with `T_p` (and with `⟨p⟩` if `p ∤ N`) commutes with `T_{p^r}`.
-/
theorem commute_op_prime_pow_right (H : HeckeOperatorFamily A k N) {z : A} {p : ℕ}
    (hp : p.Prime) (hzT : Commute z (H.op p))
    (hzD : ¬ p ∣ N → Commute z (H.diamond p)) (r : ℕ) :
    Commute z (H.op (p ^ r)) := by
  by_cases hpN : p ∣ N
  · rw [H.op_prime_pow_ramified hp hpN r]; exact hzT.pow_right r
  · rw [H.op_prime_pow_eq_heckePoly hp hpN r]
    exact commute_heckePoly hzT
      (((Nat.commute_cast z p).pow_right ((k : ℕ) - 1)).mul_right (hzD hpN)) r

/-- Pairwise commutation of prime Hecke and unramified diamond operators implies pairwise
commutation of all prime-power Hecke operators `T_{p^a}` and `T_{q^b}`. -/
theorem commute_op_prime_pow (H : HeckeOperatorFamily A k N)
    (hTT : ∀ p q, p.Prime → q.Prime → Commute (H.op p) (H.op q))
    (hTD : ∀ p q, p.Prime → q.Prime → ¬ q ∣ N → Commute (H.op p) (H.diamond q))
    (hDD : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N → Commute (H.diamond p) (H.diamond q))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a b : ℕ) :
    Commute (H.op (p ^ a)) (H.op (q ^ b)) :=
  H.commute_op_prime_pow_right hq
    (H.commute_op_prime_pow_right hp (hTT q p hq hp) (fun hpN ↦ hTD q p hq hp hpN) a).symm
    (fun hqN ↦ (H.commute_op_prime_pow_right hp (hTD p q hp hq hqN).symm
      (fun hpN ↦ hDD q p hq hp hqN hpN) a).symm) b

private theorem commute_op_of_primeFactors_subset (H : HeckeOperatorFamily A k N)
    (Q : ℕ → Prop)
    (hpow : ∀ {p q : ℕ}, p.Prime → q.Prime → Q p → Q q → ∀ a b : ℕ,
      Commute (H.op (p ^ a)) (H.op (q ^ b)))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hQm : ∀ p ∈ m.primeFactors, Q p) (hQn : ∀ q ∈ n.primeFactors, Q q) :
    Commute (H.op m) (H.op n) := by
  refine nat_pos_coprime_rec (Q := Q) (P := fun x ↦ Commute (H.op x) (H.op n))
    (by rw [H.op_one]; exact Commute.one_left _) (fun p a hp hQp _ ↦ ?_)
    (fun x y _ _ hcop hx hy ↦ by rw [H.op_mul_coprime hcop]; exact hx.mul_left hy) m hm hQm
  exact nat_pos_coprime_rec (Q := Q) (P := fun y ↦ Commute (H.op (p ^ a)) (H.op y))
    (by rw [H.op_one]; exact Commute.one_right _) (fun q b hq hQq _ ↦ hpow hp hq hQp hQq a b)
    (fun x y _ _ hcop hx hy ↦ by rw [H.op_mul_coprime hcop]; exact hx.mul_right hy) n hn hQn

/-- **Full Commutativity of the Hecke Algebra**: pairwise commutation of prime Hecke operators
`T_p` and unramified diamond operators `⟨p⟩` implies `T_m T_n = T_n T_m` for ALL `m, n ≥ 1`. -/
theorem commute_op (H : HeckeOperatorFamily A k N)
    (hTT : ∀ p q, p.Prime → q.Prime → Commute (H.op p) (H.op q))
    (hTD : ∀ p q, p.Prime → q.Prime → ¬ q ∣ N → Commute (H.op p) (H.diamond q))
    (hDD : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N → Commute (H.diamond p) (H.diamond q))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Commute (H.op m) (H.op n) :=
  H.commute_op_of_primeFactors_subset (fun _ ↦ True)
    (fun hp hq _ _ a b ↦ H.commute_op_prime_pow hTT hTD hDD hp hq a b)
    hm hn (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)

/-- **Commutativity of the Coprime-to-Level Hecke Subalgebra**: pairwise commutation of prime
Hecke and diamond operators at primes `p ∤ N` implies `T_m T_n = T_n T_m` for ALL `m, n ≥ 1`
coprime to `N`. -/
theorem commute_op_of_coprime (H : HeckeOperatorFamily A k N)
    (hTT : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N → Commute (H.op p) (H.op q))
    (hTD : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N → Commute (H.op p) (H.diamond q))
    (hDD : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N → Commute (H.diamond p) (H.diamond q))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmN : Nat.Coprime m N) (hnN : Nat.Coprime n N) :
    Commute (H.op m) (H.op n) := by
  refine H.commute_op_of_primeFactors_subset (fun p ↦ ¬ p ∣ N)
    (fun {p q} hp hq hpN hqN a b ↦ H.commute_op_prime_pow_right hq
      (H.commute_op_prime_pow_right hp (hTT q p hq hp hqN hpN)
        (fun _ ↦ hTD q p hq hp hqN hpN) a).symm
      (fun _ ↦ (H.commute_op_prime_pow_right hp (hTD p q hp hq hpN hqN).symm
        (fun _ ↦ hDD q p hq hp hqN hpN) a).symm) b) hm hn
    (fun p hp hdiv ↦ (Nat.mem_primeFactors.mp hp).1.not_dvd_one
      (hmN ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 hdiv))
    (fun q hq hdiv ↦ (Nat.mem_primeFactors.mp hq).1.not_dvd_one
      (hnN ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hq).2.1 hdiv))

private theorem primeFactors_coprime_prod {M : Type*} [CommMonoid M]
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) (g : ℕ → ℕ → M) :
    ∏ p ∈ (a * b).primeFactors, g p ((a * b).factorization p) =
      (∏ p ∈ a.primeFactors, g p (a.factorization p)) *
        (∏ p ∈ b.primeFactors, g p (b.factorization p)) := by
  have hdisj : Disjoint a.primeFactors b.primeFactors := Finset.disjoint_left.mpr fun p hpa hpb ↦
    (Nat.mem_primeFactors.mp hpa).1.not_dvd_one
      (hcop ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hpa).2.1 (Nat.mem_primeFactors.mp hpb).2.1)
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpb : ¬ p ∣ b := fun hd ↦ (Nat.mem_primeFactors.mp hp).1.not_dvd_one
      (hcop ▸ Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 hd)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpa : ¬ p ∣ a := fun hd ↦ (Nat.mem_primeFactors.mp hp).1.not_dvd_one
      (hcop ▸ Nat.dvd_gcd hd (Nat.mem_primeFactors.mp hp).2.1)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

/-- **Prime-factorization product decomposition** for a Hecke operator family in a commutative
ring `R`: for every `n ≥ 1`, `T_n = ∏_{p ∣ n} T_{p^{v_p(n)}}`. -/
theorem op_eq_prod_primeFactors {R : Type*} [CommRing R] (H : HeckeOperatorFamily R k N)
    {n : ℕ} (hn : 0 < n) :
    H.op n = ∏ p ∈ n.primeFactors, H.op (p ^ n.factorization p) := by
  refine nat_pos_coprime_rec (Q := fun _ ↦ True)
    (P := fun m ↦ H.op m = ∏ p ∈ m.primeFactors, H.op (p ^ m.factorization p))
    (by simp [H.op_one]) (fun p r hp _ hr ↦ ?_) (fun a b ha hb hcop iha ihb ↦ ?_)
    n hn (fun _ _ ↦ trivial)
  · rw [Nat.primeFactors_pow p (Nat.ne_of_gt hr), hp.primeFactors, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]
  · rw [H.op_mul_coprime hcop, iha, ihb,
      primeFactors_coprime_prod (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) hcop (fun p e ↦ H.op (p ^ e))]

/-- **Full Chebyshev/power prime-factorization expansion** in a commutative ring `R`. -/
theorem op_eq_prod_heckePoly {R : Type*} [CommRing R] (H : HeckeOperatorFamily R k N)
    {n : ℕ} (hn : 0 < n) :
    H.op n = ∏ p ∈ n.primeFactors,
      if p ∣ N then H.op p ^ n.factorization p
      else heckePoly (n.factorization p) (H.op p) ((p : R) ^ ((k : ℕ) - 1) * H.diamond p) := by
  rw [H.op_eq_prod_primeFactors hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  split_ifs with hpN
  · exact H.op_prime_pow_ramified (Nat.mem_primeFactors.mp hp).1 hpN _
  · exact H.op_prime_pow_eq_heckePoly (Nat.mem_primeFactors.mp hp).1 hpN _

/-- **General Hecke multiplication formula** (Shimura Theorem 3.24, Diamond–Shurman Prop. 5.2.1):
`T_m T_n = ∑_{d ∣ gcd(m, n)} d^{k - 1} ⟨d⟩ T_{m n / d^2}` for all `m, n ≥ 1`. -/
theorem op_mul_eq_sum_divisors (H : HeckeOperatorFamily A k N)
    (hD1 : H.diamond 1 = 1) (hDmul : ∀ a b, H.diamond (a * b) = H.diamond a * H.diamond b)
    (hDram : ∀ p, p.Prime → p ∣ N → H.diamond p = 0)
    (hTT : ∀ p q, p.Prime → q.Prime → Commute (H.op p) (H.op q))
    (hTD : ∀ p q, p.Prime → q.Prime → ¬ q ∣ N → Commute (H.op p) (H.diamond q))
    (hDD : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N → Commute (H.diamond p) (H.diamond q)) :
    ∀ {m n : ℕ}, 0 < m → 0 < n → H.op m * H.op n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : A) ^ ((k : ℕ) - 1) * H.diamond d * H.op (m * n / d ^ 2) := by
  have hD_pow : ∀ d r : ℕ, H.diamond (d ^ r) = H.diamond d ^ r := fun d r ↦ by
    induction r with | zero => simp [hD1] | succ r ih => rw [pow_succ, hDmul, ih, pow_succ]
  have hcomm_D : ∀ {d m : ℕ}, 0 < d → 0 < m → Commute (H.diamond d) (H.op m) := fun {d m} hd hm ↦ by
    refine nat_pos_coprime_rec (Q := fun _ ↦ True) (P := fun x ↦ Commute (H.diamond x) (H.op m))
      (by rw [hD1]; exact Commute.one_left _) (fun p r hp _ _ ↦ ?_)
      (fun a b _ _ _ ha hb ↦ by rw [hDmul]; exact ha.mul_left hb) d hd (fun _ _ ↦ trivial)
    rw [hD_pow]; refine Commute.pow_left ?_ r
    by_cases hpN : p ∣ N
    · rw [hDram p hp hpN]; exact Commute.zero_left _
    · exact nat_pos_coprime_rec (Q := fun _ ↦ True) (P := fun y ↦ Commute (H.diamond p) (H.op y))
        (by rw [H.op_one]; exact Commute.one_right _)
        (fun q e hq _ _ ↦ H.commute_op_prime_pow_right hq (hTD q p hq hp hpN).symm
          (fun hqN ↦ hDD p q hp hq hpN hqN) e)
        (fun a b _ _ hc ha hb ↦ by rw [H.op_mul_coprime hc]; exact ha.mul_right hb)
        m hm (fun _ _ ↦ trivial)
  have hpp : ∀ {p : ℕ}, p.Prime → ∀ a b : ℕ, H.op (p ^ a) * H.op (p ^ b) =
      ∑ d ∈ (Nat.gcd (p ^ a) (p ^ b)).divisors,
        (d : A) ^ ((k : ℕ) - 1) * H.diamond d * H.op (p ^ a * p ^ b / d ^ 2) := by
    intro p hp a b
    have hgcd : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
      · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]
    rw [hgcd, Nat.sum_divisors_prime_pow hp]
    rw [Finset.sum_congr rfl fun j hj ↦ show ((p ^ j : ℕ) : A) ^ ((k : ℕ) - 1) *
          H.diamond (p ^ j) * H.op (p ^ a * p ^ b / (p ^ j) ^ 2) =
        ((p : A) ^ ((k : ℕ) - 1) * H.diamond p) ^ j * H.op (p ^ (a + b - 2 * j)) by
      have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcp := ((Nat.commute_cast (H.diamond p) p).symm).pow_left ((k : ℕ) - 1)
      rw [← pow_add, ← pow_mul, mul_comm j 2, Nat.pow_div (by omega) hp.pos, hD_pow, Nat.cast_pow,
        ← pow_mul, mul_comm j ((k : ℕ) - 1), pow_mul, ← hcp.mul_pow]]
    by_cases hpN : p ∣ N
    · rw [H.op_prime_pow_mul_ramified hp hpN a b, hDram p hp hpN, mul_zero, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0; rw [zero_pow hj0, zero_mul]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
    · exact H.op_prime_pow_mul_coprime hp hpN (hTD p p hp hp hpN) a b
  suffices hmain : ∀ Np : ℕ, ∀ {m n : ℕ}, m * n = Np → 0 < m → 0 < n → H.op m * H.op n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : A) ^ ((k : ℕ) - 1) * H.diamond d * H.op (m * n / d ^ 2) from
    fun {m n} hm hn ↦ hmain (m * n) rfl hm hn
  intro Np
  induction Np using Nat.strong_induction_on with
  | ind Np ih =>
    intro m n hmn hm hn
    by_cases h1 : m * n = 1
    · rcases mul_eq_one.mp h1 with ⟨rfl, rfl⟩; simp [H.op_one, hD1]
    · have hp := Nat.minFac_prime h1
      set p := (m * n).minFac; set a := m.factorization p; set b := n.factorization p
      have hab_pos : 0 < a + b := by
        rcases hp.dvd_mul.mp (Nat.minFac_dvd (m * n)) with hpm | hpn
        · exact Nat.add_pos_left (Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hm) hpm) b
        · exact Nat.add_pos_right a (Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hn) hpn)
      set m' := m / p ^ a; set n' := n / p ^ b
      have hm_eq := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hn_eq := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hm'_pos := Nat.div_pos (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) (pow_pos hp.pos a)
      have hn'_pos := Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)) (pow_pos hp.pos b)
      have hcop_m := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hm)).pow_left a
      have hcop_n := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left b
      have hcop_pm' := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hm))
      have hcop_pn' := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hn))
      have hcop_pab : Nat.Coprime (p ^ a * p ^ b) (m' * n') := by
        rw [← pow_add]; exact (hcop_pm'.mul_right hcop_pn').pow_left (a + b)
      have hprod_eq : (p ^ a * p ^ b) * (m' * n') = m * n := by
        calc (p ^ a * p ^ b) * (m' * n') = (p ^ a * m') * (p ^ b * n') := by ring
          _ = m * n := by rw [hm_eq, hn_eq]
      have hlt : m' * n' < Np := by
        rw [← hmn, ← hprod_eq]
        exact lt_mul_of_one_lt_left (Nat.mul_pos hm'_pos hn'_pos)
          (by rw [← pow_add]; exact one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hab_pos))
      have hgcd_split : Nat.gcd m n = Nat.gcd (p ^ a) (p ^ b) * Nat.gcd m' n' := by
        rw [← hm_eq, ← hn_eq, Nat.gcd_comm, Nat.Coprime.gcd_mul (p ^ b * n') hcop_m,
          (hcop_pn'.pow_left a).symm.gcd_mul_right_cancel (p ^ b),
          (hcop_pm'.pow_left b).gcd_mul_left_cancel n', Nat.gcd_comm (p ^ b), Nat.gcd_comm n']
      have hcop_gcds : Nat.Coprime (Nat.gcd (p ^ a) (p ^ b)) (Nat.gcd m' n') :=
        hcop_pab.coprime_dvd_left (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_right _ _))
          |>.coprime_dvd_right (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_right _ _))
      rw [← hm_eq, ← hn_eq, H.op_mul_coprime hcop_m, H.op_mul_coprime hcop_n, mul_assoc,
        ← mul_assoc (H.op m'), (H.commute_op hTT hTD hDD hm'_pos (pow_pos hp.pos b)).eq,
        mul_assoc (H.op (p ^ b)), ← mul_assoc, hpp hp a b,
        ih (m' * n') hlt rfl hm'_pos hn'_pos, hm_eq, hn_eq, hgcd_split,
        sum_divisors_mul_coprime hcop_gcds, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
      have hd₁_sq : d₁ ^ 2 ∣ p ^ a * p ^ b := by
        rw [sq]; exact mul_dvd_mul ((Nat.mem_divisors.mp hd₁).1.trans (Nat.gcd_dvd_left _ _))
          ((Nat.mem_divisors.mp hd₁).1.trans (Nat.gcd_dvd_right _ _))
      have hd₂_sq : d₂ ^ 2 ∣ m' * n' := by
        rw [sq]; exact mul_dvd_mul ((Nat.mem_divisors.mp hd₂).1.trans (Nat.gcd_dvd_left _ _))
          ((Nat.mem_divisors.mp hd₂).1.trans (Nat.gcd_dvd_right _ _))
      have hq₁_pos := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hp.pos b))
        hd₁_sq) (pow_pos (Nat.pos_of_mem_divisors hd₁) 2)
      have hcop_q := hcop_pab.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_sq)
        |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂_sq)
      have hdiv_eq : (p ^ a * p ^ b / d₁ ^ 2) * (m' * n' / d₂ ^ 2) = m * n / (d₁ * d₂) ^ 2 := by
        rw [← hprod_eq, mul_pow]; exact (Nat.mul_div_mul_comm hd₁_sq hd₂_sq).symm
      have hc1a := (Nat.commute_cast (H.op (p ^ a * p ^ b / d₁ ^ 2)) d₂).pow_right ((k : ℕ) - 1)
      have hc1b := (hcomm_D (Nat.pos_of_mem_divisors hd₂) hq₁_pos).symm
      have hc2 := (Nat.commute_cast (H.diamond d₁) d₂).pow_right ((k : ℕ) - 1)
      rw [Nat.cast_mul, (Nat.commute_cast (d₁ : A) d₂).mul_pow, hDmul, ← hdiv_eq,
        H.op_mul_coprime hcop_q]
      simp only [mul_assoc]
      rw [← mul_assoc (H.op _), hc1a.eq, mul_assoc, ← mul_assoc (H.op _), hc1b.eq,
        ← mul_assoc (H.diamond d₁), hc2.eq]; simp only [mul_assoc]

end HeckeOperatorFamily

end AbstractHeckeFamily

/-! ### 3. Explicit Action on Formal `q`-Expansion Fourier Series -/

section FourierSeriesAction

variable {R : Type*} [CommRing R]

/-- **Explicit Hecke action on formal `q`-expansion Fourier series** of positive weight `k : ℕ+`
(`k ≥ 1`) and character `χ : ℕ → R`:
`(T_n a)(m) = ∑_{d ∣ gcd(m, n)} χ(d) d^{k - 1} a(m n / d^2)`. -/
@[expose] def heckeFourierFun (k : ℕ+) (χ : ℕ → R) (n : ℕ) (a : ℕ → R) (m : ℕ) : R :=
  ∑ d ∈ (Nat.gcd m n).divisors, χ d * (d : R) ^ ((k : ℕ) - 1) * a (m * n / d ^ 2)

/-- The `R`-linear endomorphism `heckeFourierOp k χ n : Module.End R (ℕ → R)`. -/
@[expose] def heckeFourierOp (k : ℕ+) (χ : ℕ → R) (n : ℕ) : Module.End R (ℕ → R) where
  toFun := heckeFourierFun k χ n
  map_add' a b := by
    ext m; simp only [heckeFourierFun, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext m
    simp only [heckeFourierFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Pointwise evaluation formula for `heckeFourierOp`. -/
theorem heckeFourierOp_apply (k : ℕ+) (χ : ℕ → R) (n : ℕ) (a : ℕ → R) (m : ℕ) :
    (heckeFourierOp k χ n a) m =
      ∑ d ∈ (Nat.gcd m n).divisors, χ d * (d : R) ^ ((k : ℕ) - 1) * a (m * n / d ^ 2) := rfl

/-- First Fourier coefficient formula: `(T_n a)(1) = χ(1) a(n)`. -/
theorem heckeFourierOp_apply_one (k : ℕ+) (χ : ℕ → R) (n : ℕ) (a : ℕ → R) :
    (heckeFourierOp k χ n a) 1 = χ 1 * a n := by
  simp [heckeFourierOp_apply]

/-- Constant-term formula: `(T_n a)(0) = (∑_{d ∣ n} χ(d) d^{k - 1}) a(0)`. -/
theorem heckeFourierOp_apply_zero (k : ℕ+) (χ : ℕ → R) (n : ℕ) (a : ℕ → R) :
    (heckeFourierOp k χ n a) 0 =
      (∑ d ∈ n.divisors, χ d * (d : R) ^ ((k : ℕ) - 1)) * a 0 := by
  simp only [heckeFourierOp_apply, Nat.gcd_zero_left, zero_mul, Nat.zero_div, Finset.sum_mul]

/-- Identity operator: when `χ 1 = 1`, `heckeFourierOp k χ 1 = 1`. -/
theorem heckeFourierOp_one (k : ℕ+) {χ : ℕ → R} (hχ1 : χ 1 = 1) :
    heckeFourierOp k χ 1 = 1 := by
  ext a m; simp [heckeFourierOp_apply, hχ1]

/-- Prime Hecke operator formula on Fourier series: for a prime `p` and `χ 1 = 1`,
`(T_p a)(m) = a(p m) + [p ∣ m] χ(p) p^{k - 1} a(m / p)`. -/
theorem heckeFourierOp_prime_apply (k : ℕ+) {χ : ℕ → R} (hχ1 : χ 1 = 1) {p : ℕ} (hp : p.Prime)
    (a : ℕ → R) (m : ℕ) :
    (heckeFourierOp k χ p a) m =
      a (p * m) + if p ∣ m then χ p * (p : R) ^ ((k : ℕ) - 1) * a (m / p) else 0 := by
  rw [heckeFourierOp_apply]
  by_cases hpm : p ∣ m
  · have hdiv : m * p / p ^ 2 = m / p := by rw [sq, Nat.mul_div_mul_right _ _ hp.pos]
    rw [Nat.gcd_eq_right hpm, hp.divisors, Finset.sum_pair hp.ne_one.symm, hdiv]
    simp only [hpm, ↓reduceIte, hχ1, Nat.cast_one, one_pow, one_mul, mul_one, Nat.div_one,
      mul_comm m p]
  · have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
    rw [hcop.gcd_eq_one]; simp [hpm, hχ1, mul_comm m p]

/-- **Unconditional coprime multiplicativity** of `heckeFourierOp` on `ℕ → R`. -/
theorem heckeFourierOp_mul_coprime (k : ℕ+) {χ : ℕ → R}
    (hχmul : ∀ {x y : ℕ}, Nat.Coprime x y → χ (x * y) = χ x * χ y)
    {r s : ℕ} (hrs : Nat.Coprime r s) :
    heckeFourierOp k χ (r * s) = heckeFourierOp k χ r * heckeFourierOp k χ s := by
  ext a m
  change (heckeFourierOp k χ (r * s) a) m = (heckeFourierOp k χ r (heckeFourierOp k χ s a)) m
  rw [heckeFourierOp_apply, heckeFourierOp_apply, Nat.Coprime.gcd_mul m hrs,
    sum_divisors_mul_coprime
      (hrs.coprime_dvd_left (Nat.gcd_dvd_right m r) |>.coprime_dvd_right (Nat.gcd_dvd_right m s))]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [heckeFourierOp_apply, Finset.mul_sum]
  have hd₁_m := (Nat.mem_divisors.mp hd₁).1.trans (Nat.gcd_dvd_left m r)
  have hd₁_r := (Nat.mem_divisors.mp hd₁).1.trans (Nat.gcd_dvd_right m r)
  have hd₁_sq : d₁ ^ 2 ∣ m * r := by rw [sq]; exact mul_dvd_mul hd₁_m hd₁_r
  have hcop_d₁_s := hrs.coprime_dvd_left hd₁_r
  have hgcd_inner : Nat.gcd (m * r / d₁ ^ 2) s = Nat.gcd m s := by
    have hmd : m * r / d₁ ^ 2 = (m / d₁) * (r / d₁) := by
      rw [sq]; exact Nat.mul_div_mul_comm hd₁_m hd₁_r
    rw [hmd, (hrs.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_r)).gcd_mul_right_cancel]
    conv_rhs => rw [← Nat.mul_div_cancel' hd₁_m]
    exact (hcop_d₁_s.gcd_mul_left_cancel (m / d₁)).symm
  rw [hgcd_inner]
  refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  rw [show m * (r * s) / (d₁ * d₂) ^ 2 = m * r / d₁ ^ 2 * s / d₂ ^ 2 by
      rw [mul_pow, ← mul_assoc, ← Nat.div_div_eq_div_mul, ← Nat.div_mul_right_comm hd₁_sq s],
    hχmul (hcop_d₁_s.coprime_dvd_right ((Nat.mem_divisors.mp hd₂).1.trans (Nat.gcd_dvd_right m s))),
    Nat.cast_mul, mul_pow]; ring

private theorem heckeFourierOp_prime_pow_apply_pos (k : ℕ+) {χ : ℕ → R}
    (hχ1 : χ 1 = 1) (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    {p : ℕ} (hp : p.Prime) (s : ℕ) (a : ℕ → R) {m : ℕ} (hm : 0 < m) :
    (heckeFourierOp k χ (p ^ s) a) m =
      ∑ j ∈ Finset.range (min (m.factorization p) s + 1),
        (χ p * (p : R) ^ ((k : ℕ) - 1)) ^ j * a (m * p ^ s / p ^ (2 * j)) := by
  have hχ_pow : ∀ j : ℕ, χ (p ^ j) = χ p ^ j := fun j ↦ by
    induction j with
    | zero => simp [hχ1]
    | succ j ih => rw [pow_succ, hχmul, ih, pow_succ]
  have hgcd : Nat.gcd m (p ^ s) = p ^ min (m.factorization p) s := by
    set v := m.factorization p
    have hm_split := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hcop : Nat.Coprime (m / p ^ v) (p ^ s) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hm))).symm).pow_right s
    conv_lhs => rw [← hm_split]
    rw [hcop.gcd_mul_right_cancel]
    rcases le_total v s with hvs | hsv
    · rw [min_eq_left hvs, Nat.gcd_eq_left (pow_dvd_pow p hvs)]
    · rw [min_eq_right hsv, Nat.gcd_eq_right (pow_dvd_pow p hsv)]
  rw [heckeFourierOp_apply, hgcd, Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hχ_pow, Nat.cast_pow, ← pow_mul, mul_comm j ((k : ℕ) - 1), pow_mul, ← mul_pow, ← pow_mul,
      mul_comm j 2]

/-- **Unconditional prime-power Hecke recurrence** on formal `q`-expansion Fourier series:
`T_{p^{r+2}} = T_p ∘ T_{p^{r+1}} - (p^{k - 1} χ(p)) • T_{p^r}` identically on `ℕ → R`. -/
theorem heckeFourierOp_prime_pow_succ_succ (k : ℕ+) {χ : ℕ → R}
    (hχ1 : χ 1 = 1) (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    heckeFourierOp k χ (p ^ (r + 2)) =
      heckeFourierOp k χ p * heckeFourierOp k χ (p ^ (r + 1)) -
        ((p : R) ^ ((k : ℕ) - 1) * χ p) • heckeFourierOp k χ (p ^ r) := by
  have hχ_pow : ∀ j : ℕ, χ (p ^ j) = χ p ^ j := fun j ↦ by
    induction j with | zero => simp [hχ1] | succ j ih => rw [pow_succ, hχmul, ih, pow_succ]
  set t : R := χ p * (p : R) ^ ((k : ℕ) - 1) with ht_def
  ext a m
  change (heckeFourierOp k χ (p ^ (r + 2)) a) m =
    (heckeFourierOp k χ p (heckeFourierOp k χ (p ^ (r + 1)) a)) m -
      ((p : R) ^ ((k : ℕ) - 1) * χ p) * (heckeFourierOp k χ (p ^ r) a) m
  rw [show (p : R) ^ ((k : ℕ) - 1) * χ p = t from mul_comm _ _, heckeFourierOp_prime_apply k hχ1 hp]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [dvd_zero, ↓reduceIte, mul_zero, Nat.zero_div, heckeFourierOp_apply_zero,
      Nat.sum_divisors_prime_pow hp, ← ht_def]
    have hsum_t : ∀ s : ℕ,
        ∑ j ∈ Finset.range (s + 1), χ (p ^ j) * ((p ^ j : ℕ) : R) ^ ((k : ℕ) - 1) =
          ∑ j ∈ Finset.range (s + 1), t ^ j := fun s ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hχ_pow, Nat.cast_pow, ← pow_mul, mul_comm j ((k : ℕ) - 1), pow_mul, ← mul_pow, ht_def]
    rw [hsum_t (r + 2), hsum_t (r + 1), hsum_t r,
      Finset.sum_range_succ (f := fun j ↦ t ^ j) (r + 2),
      Finset.sum_range_succ (f := fun j ↦ t ^ j) (r + 1)]; ring
  · have hv_pm : (p * m).factorization p = m.factorization p + 1 := by
      rw [Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hm), Finsupp.add_apply,
        hp.factorization_self, add_comm]
    rw [heckeFourierOp_prime_pow_apply_pos k hχ1 hχmul hp (r + 2) a hm,
      heckeFourierOp_prime_pow_apply_pos k hχ1 hχmul hp (r + 1) a (Nat.mul_pos hp.pos hm),
      heckeFourierOp_prime_pow_apply_pos k hχ1 hχmul hp r a hm, hv_pm]
    by_cases hpm : p ∣ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hpm).elim)]
      have hdiv_pos := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
      have hv_pos := Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hm) hpm
      have hv_div : (m / p).factorization p = m.factorization p - 1 := by
        have h := congrArg (fun x ↦ x.factorization p) (Nat.mul_div_cancel' hpm)
        rw [Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hdiv_pos), Finsupp.add_apply,
          hp.factorization_self] at h; omega
      rw [heckeFourierOp_prime_pow_apply_pos k hχ1 hχmul hp (r + 1) a hdiv_pos, hv_div]
      set v := m.factorization p
      rw [show min (v + 1) (r + 1) = min v r + 1 by omega,
        Finset.sum_range_succ' _ (min v r + 1),
        show ∑ j ∈ Finset.range (min v r + 1),
            t ^ (j + 1) * a (p * m * p ^ (r + 1) / p ^ (2 * (j + 1))) =
          t * ∑ j ∈ Finset.range (min v r + 1), t ^ j * a (m * p ^ r / p ^ (2 * j)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [show p * m * p ^ (r + 1) = m * p ^ r * p ^ 2 by ring,
              show p ^ (2 * (j + 1)) = p ^ (2 * j) * p ^ 2 by rw [Nat.mul_add, mul_one, pow_add],
              Nat.mul_div_mul_right _ _ (pow_pos hp.pos 2), pow_succ', mul_assoc],
        show t * ∑ j ∈ Finset.range (min (v - 1) (r + 1) + 1),
            t ^ j * a (m / p * p ^ (r + 1) / p ^ (2 * j)) =
          ∑ j ∈ Finset.range (min v (r + 2)),
            t ^ (j + 1) * a (m * p ^ (r + 2) / p ^ (2 * (j + 1))) by
          rw [show min (v - 1) (r + 1) + 1 = min v (r + 2) by omega, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : m / p * p ^ (r + 1) * p ^ 2 = m * p ^ (r + 2) := by
            calc m / p * p ^ (r + 1) * p ^ 2 = (m / p * p) * p ^ (r + 2) := by ring
              _ = m * p ^ (r + 2) := by rw [Nat.div_mul_cancel hpm]
          have harg : m * p ^ (r + 2) / p ^ (2 * (j + 1)) = m / p * p ^ (r + 1) / p ^ (2 * j) := by
            rw [show p ^ (2 * (j + 1)) = p ^ (2 * j) * p ^ 2 by rw [Nat.mul_add, mul_one, pow_add],
              ← h1, Nat.mul_div_mul_right _ _ (pow_pos hp.pos 2)]
          rw [harg, pow_succ', mul_assoc, ht_def]; ring,
        Finset.sum_range_succ' _ (min v (r + 2)),
        show p * m * p ^ (r + 1) = m * p ^ (r + 2) by ring]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hpm h).elim), add_zero]
      simp only [Nat.factorization_eq_zero_of_not_dvd hpm, zero_add,
        Nat.min_eq_left (Nat.zero_le _), Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le r)),
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
        mul_zero, Nat.div_one, mul_one]
      rw [show p * m * p ^ (r + 1) = m * p ^ (r + 2) by ring,
        show m * p ^ (r + 2) / p ^ 2 = m * p ^ r by
          rw [show m * p ^ (r + 2) = m * p ^ r * p ^ 2 by ring,
            Nat.mul_div_cancel _ (pow_pos hp.pos 2)]]; ring

/-- Ramified prime-power law for `heckeFourierOp`: whenever `χ p = 0`, `T_{p^r} = T_p^r`. -/
theorem heckeFourierOp_prime_pow_of_char_zero (k : ℕ+) {χ : ℕ → R}
    (hχ1 : χ 1 = 1) (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    {p : ℕ} (hp : p.Prime) (hχp : χ p = 0) (r : ℕ) :
    heckeFourierOp k χ (p ^ r) = heckeFourierOp k χ p ^ r := by
  induction r using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp [heckeFourierOp_one k hχ1] | 1 => simp
    | m + 2 => rw [heckeFourierOp_prime_pow_succ_succ k hχ1 hχmul hp m, hχp, mul_zero, zero_smul,
        sub_zero, ih (m + 1) (by omega), ← pow_succ']

/-- **Canonical `HeckeOperatorFamily` instance** on `Module.End R (ℕ → R)`. -/
@[expose] def heckeFourierFamily (k : ℕ+) (N : ℕ) (χ : ℕ → R)
    (hχ1 : χ 1 = 1) (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    (hχram : ∀ p, p.Prime → p ∣ N → χ p = 0) :
    HeckeOperatorFamily (Module.End R (ℕ → R)) k N where
  op := heckeFourierOp k χ
  diamond d := χ d • (1 : Module.End R (ℕ → R))
  op_one := heckeFourierOp_one k hχ1
  op_mul_coprime hrs := heckeFourierOp_mul_coprime k (fun _ ↦ hχmul _ _) hrs
  op_prime_pow_succ_succ {p} hp _ r := by
    rw [heckeFourierOp_prime_pow_succ_succ k hχ1 hχmul hp r]
    congr 1
    have hnat : ((p : Module.End R (ℕ → R)) ^ ((k : ℕ) - 1)) =
        ((p : R) ^ ((k : ℕ) - 1)) • (1 : Module.End R (ℕ → R)) := by
      rw [show (p : Module.End R (ℕ → R)) = (p : R) • (1 : Module.End R (ℕ → R)) by ext a m; simp,
        smul_pow, one_pow]
    rw [hnat]; ext a m; simp [mul_assoc, mul_comm]
  op_prime_pow_ramified hp hpN r :=
    heckeFourierOp_prime_pow_of_char_zero k hχ1 hχmul hp (hχram _ hp hpN) r

/-- **Unconditional full commutativity of `heckeFourierOp`** for ALL `m, n ≥ 1`. -/
theorem heckeFourierOp_commute (k : ℕ+) {χ : ℕ → R}
    (hχ1 : χ 1 = 1) (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Commute (heckeFourierOp k χ m) (heckeFourierOp k χ n) := by
  let H := heckeFourierFamily k 1 χ hχ1 hχmul (fun p hp h1 ↦ (hp.not_dvd_one h1).elim)
  refine H.commute_op (fun p q hp hq ↦ ?_) (fun p q _ _ _ ↦ ?_) (fun p q _ _ _ _ ↦ ?_) hm hn
  · by_cases hpq : p = q
    · subst hpq; exact Commute.refl _
    · have hcop := (Nat.coprime_primes hp hq).mpr hpq
      change heckeFourierOp k χ p * heckeFourierOp k χ q =
        heckeFourierOp k χ q * heckeFourierOp k χ p
      rw [← heckeFourierOp_mul_coprime k (fun _ ↦ hχmul _ _) hcop,
        ← heckeFourierOp_mul_coprime k (fun _ ↦ hχmul _ _) hcop.symm, mul_comm]
  · change Commute (heckeFourierOp k χ p) (χ q • (1 : Module.End R (ℕ → R)))
    rw [Commute, SemiconjBy]; ext a j; simp
  · change Commute (χ p • (1 : Module.End R (ℕ → R))) (χ q • (1 : Module.End R (ℕ → R)))
    rw [Commute, SemiconjBy]; ext a j; simp [mul_left_comm]

end FourierSeriesAction

/-! ### 4. Normalized Eigenforms, Converse Reconstruction, and Formal Euler Products -/

section EigenformsAndEulerProducts

variable {R : Type*} [CommRing R]

/-- **Formal Hecke eigenform** of positive weight `k : ℕ+`: a sequence `a : ℕ → R` with
`T_n a = lam n • a` for `n ≥ 1`. -/
@[expose] def IsHeckeEigenform (k : ℕ+) (χ : ℕ → R) (a lam : ℕ → R) : Prop :=
  ∀ n : ℕ, 0 < n → heckeFourierOp k χ n a = lam n • a

namespace IsHeckeEigenform

/-- **Eigenform coefficient recovery**: `a(n) = λ_n a(1)` for every `n ≥ 1`. -/
theorem coeff_eq_mul_one {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (heig : IsHeckeEigenform k χ a lam) {n : ℕ} (hn : 0 < n) : a n = lam n * a 1 := by
  have h := congrFun (heig n hn) 1; rwa [heckeFourierOp_apply_one, hχ1, one_mul] at h

/-- If a Hecke eigenform has `a(1) = 0`, then `a(n) = 0` for every `n ≥ 1`. -/
theorem coeff_eq_zero_of_one_eq_zero {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 0) {n : ℕ} (hn : 0 < n) : a n = 0 := by
  rw [heig.coeff_eq_mul_one hχ1 hn, ha1, mul_zero]

/-- If a cuspidal Hecke eigenform (`a(0) = 0`) has `a(1) = 0`, then `a = 0` identically. -/
theorem eq_zero_of_cuspidal_one_eq_zero {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (heig : IsHeckeEigenform k χ a lam) (ha0 : a 0 = 0) (ha1 : a 1 = 0) : a = 0 := by
  ext n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ha0
  · exact heig.coeff_eq_zero_of_one_eq_zero hχ1 ha1 hn

/-- For a **normalized Hecke eigenform** (`a(1) = 1`), `a(n) = λ_n` for all `n ≥ 1`. -/
theorem coeff_eq_eigenvalue {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 1) {n : ℕ} (hn : 0 < n) : a n = lam n := by
  rw [heig.coeff_eq_mul_one hχ1 hn, ha1, mul_one]

/-- **Coprime multiplicativity of normalized eigenform coefficients**. -/
theorem mul_coprime {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (hχmul : ∀ {x y : ℕ}, Nat.Coprime x y → χ (x * y) = χ x * χ y)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 1)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) : a (m * n) = a m * a n := by
  have h1 := congrFun (congrArg (fun f : Module.End R (ℕ → R) ↦ f a)
    (heckeFourierOp_mul_coprime k hχmul hmn)) 1
  rw [mul_apply_eq_comp, heig (m * n) (Nat.mul_pos hm hn), heig n hn, map_smul, heig m hm] at h1
  simp only [Pi.smul_apply, smul_eq_mul, ha1, mul_one] at h1
  rw [heig.coeff_eq_eigenvalue hχ1 ha1 (Nat.mul_pos hm hn),
    heig.coeff_eq_eigenvalue hχ1 ha1 hm, heig.coeff_eq_eigenvalue hχ1 ha1 hn, h1, mul_comm]

/-- **Prime-power recurrence for normalized eigenform coefficients**. -/
theorem prime_pow_succ_succ {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 1) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    a (p ^ (r + 2)) =
      a p * a (p ^ (r + 1)) - χ p * (p : R) ^ ((k : ℕ) - 1) * a (p ^ r) := by
  have h := congrFun (congrArg (fun f : Module.End R (ℕ → R) ↦ f a)
    (heckeFourierOp_prime_pow_succ_succ k hχ1 hχmul hp r)) 1
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h
  rw [heig (p ^ (r + 2)) (pow_pos hp.pos _), heig (p ^ (r + 1)) (pow_pos hp.pos _),
    map_smul, heig p hp.pos, heig (p ^ r) (pow_pos hp.pos _)] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha1, mul_one] at h
  rw [heig.coeff_eq_eigenvalue hχ1 ha1 (pow_pos hp.pos _),
    heig.coeff_eq_eigenvalue hχ1 ha1 hp.pos,
    heig.coeff_eq_eigenvalue hχ1 ha1 (pow_pos hp.pos _),
    heig.coeff_eq_eigenvalue hχ1 ha1 (pow_pos hp.pos _), h]; ring

/-- Closed Hecke–Chebyshev evaluation of prime-power coefficients of a normalized eigenform. -/
theorem prime_pow_eq_heckePoly {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 1) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    a (p ^ r) = heckePoly r (a p) (χ p * (p : R) ^ ((k : ℕ) - 1)) := by
  induction r using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp [ha1] | 1 => simp
    | m + 2 => rw [heig.prime_pow_succ_succ hχ1 hχmul ha1 hp m, heckePoly_succ_succ,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Ramified prime-power law for normalized eigenform coefficients (`χ p = 0`). -/
theorem prime_pow_of_char_zero {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 1)
    {p : ℕ} (hp : p.Prime) (hχp : χ p = 0) (r : ℕ) : a (p ^ r) = a p ^ r := by
  rw [heig.prime_pow_eq_heckePoly hχ1 hχmul ha1 hp r, hχp, zero_mul, heckePoly_zero_right]

end IsHeckeEigenform

/-- **Converse eigenform reconstruction**: `a(0) = 0`,
`a(n) = ∏_{p ∣ n} heckePoly (v_p(n)) (c p) (χ(p) p^{k - 1})` for `n ≥ 1` (`k : ℕ+`). -/
@[expose] def eigenCoeffFromPrimes (k : ℕ+) (χ c : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    heckePoly (n.factorization p) (c p) (χ p * (p : R) ^ ((k : ℕ) - 1))

/-- Zero coefficient `eigenCoeffFromPrimes k χ c 0 = 0`. -/
@[simp] theorem eigenCoeffFromPrimes_zero (k : ℕ+) (χ c : ℕ → R) :
    eigenCoeffFromPrimes k χ c 0 = 0 := rfl

/-- Normalization `eigenCoeffFromPrimes k χ c 1 = 1`. -/
@[simp] theorem eigenCoeffFromPrimes_one (k : ℕ+) (χ c : ℕ → R) :
    eigenCoeffFromPrimes k χ c 1 = 1 := by simp [eigenCoeffFromPrimes]

/-- Prime-power evaluation of `eigenCoeffFromPrimes`. -/
theorem eigenCoeffFromPrimes_prime_pow (k : ℕ+) (χ c : ℕ → R) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    eigenCoeffFromPrimes k χ c (p ^ r) =
      heckePoly r (c p) (χ p * (p : R) ^ ((k : ℕ) - 1)) := by
  rcases r with _ | r
  · simp
  · have hne : p ^ (r + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [eigenCoeffFromPrimes, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
      Nat.primeFactors_pow p (Nat.succ_ne_zero r), hp.primeFactors, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]

/-- Prime evaluation `eigenCoeffFromPrimes k χ c p = c p`. -/
theorem eigenCoeffFromPrimes_prime (k : ℕ+) (χ c : ℕ → R) {p : ℕ} (hp : p.Prime) :
    eigenCoeffFromPrimes k χ c p = c p := by
  simpa using eigenCoeffFromPrimes_prime_pow k χ c hp 1

/-- Coprime multiplicativity of `eigenCoeffFromPrimes`. -/
theorem eigenCoeffFromPrimes_mul_coprime (k : ℕ+) (χ c : ℕ → R) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    eigenCoeffFromPrimes k χ c (m * n) =
      eigenCoeffFromPrimes k χ c m * eigenCoeffFromPrimes k χ c n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hm0 := Nat.ne_of_gt hm; have hn0 := Nat.ne_of_gt hn
  rw [eigenCoeffFromPrimes, eigenCoeffFromPrimes, eigenCoeffFromPrimes,
    ite_eq_right_iff.mpr (fun h ↦ (mul_ne_zero hm0 hn0 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim)]
  exact HeckeOperatorFamily.primeFactors_coprime_prod hm0 hn0 hmn
    (fun p e ↦ heckePoly e (c p) (χ p * (p : R) ^ ((k : ℕ) - 1)))

/-- **Converse Eigenform Reconstruction Theorem**: `eigenCoeffFromPrimes k χ c` is an
unconditional normalized cuspidal Hecke eigenform for `heckeFourierOp k χ`. -/
theorem isHeckeEigenform_eigenCoeffFromPrimes (k : ℕ+) {χ : ℕ → R} (c : ℕ → R)
    (hχ1 : χ 1 = 1) (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y) :
    IsHeckeEigenform k χ (eigenCoeffFromPrimes k χ c) (eigenCoeffFromPrimes k χ c) := by
  have hprime : ∀ {p : ℕ}, p.Prime →
      heckeFourierOp k χ p (eigenCoeffFromPrimes k χ c) = c p • eigenCoeffFromPrimes k χ c := by
    intro p hp; ext m
    rw [heckeFourierOp_prime_apply k hχ1 hp, Pi.smul_apply, smul_eq_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
    by_cases hpm : p ∣ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hpm).elim)]
      let v := m.factorization p; let r := v - 1; let m' := m / p ^ v
      have hm_eq : p ^ (r + 1) * m' = m := by
        rw [show r + 1 = v from Nat.sub_add_cancel
          (Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hm) hpm)]
        exact Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hm))
      rw [show p * m = p ^ (r + 2) * m' by rw [← hm_eq]; ring,
        show m / p = p ^ r * m' by
          rw [← hm_eq, pow_succ, mul_assoc, mul_comm p m', ← mul_assoc,
            Nat.mul_div_cancel _ hp.pos],
        ← hm_eq, eigenCoeffFromPrimes_mul_coprime k χ c (hcop.pow_left (r + 2)),
        eigenCoeffFromPrimes_mul_coprime k χ c (hcop.pow_left r),
        eigenCoeffFromPrimes_mul_coprime k χ c (hcop.pow_left (r + 1)),
        eigenCoeffFromPrimes_prime_pow k χ c hp (r + 2),
        eigenCoeffFromPrimes_prime_pow k χ c hp r,
        eigenCoeffFromPrimes_prime_pow k χ c hp (r + 1), heckePoly_succ_succ]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hpm h).elim), add_zero,
        eigenCoeffFromPrimes_mul_coprime k χ c (hp.coprime_iff_not_dvd.mpr hpm),
        eigenCoeffFromPrimes_prime k χ c hp]
  have hpp : ∀ {p : ℕ}, p.Prime → ∀ r : ℕ,
      heckeFourierOp k χ (p ^ r) (eigenCoeffFromPrimes k χ c) =
        eigenCoeffFromPrimes k χ c (p ^ r) • eigenCoeffFromPrimes k χ c := fun {p} hp r ↦ by
    induction r using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [heckeFourierOp_one k hχ1]
      | 1 => simpa [eigenCoeffFromPrimes_prime k χ c hp] using hprime hp
      | m + 2 =>
        rw [heckeFourierOp_prime_pow_succ_succ k hχ1 hχmul hp m, LinearMap.sub_apply,
          mul_apply_eq_comp, LinearMap.smul_apply, ih (m + 1) (by omega),
          ih m (by omega), map_smul, hprime hp, smul_smul, smul_smul, ← sub_smul]
        congr 1; simp only [eigenCoeffFromPrimes_prime_pow k χ c hp, heckePoly_succ_succ]; ring
  intro n hn
  refine nat_pos_coprime_rec (Q := fun _ ↦ True)
    (P := fun m ↦ heckeFourierOp k χ m (eigenCoeffFromPrimes k χ c) =
      eigenCoeffFromPrimes k χ c m • eigenCoeffFromPrimes k χ c)
    (by simp [heckeFourierOp_one k hχ1]) (fun p r hp _ _ ↦ hpp hp r)
    (fun x y _ _ hcop ihx ihy ↦ by
      rw [heckeFourierOp_mul_coprime k (fun _ ↦ hχmul _ _) hcop, mul_apply_eq_comp, ihy,
        map_smul, ihx, smul_smul, mul_comm, eigenCoeffFromPrimes_mul_coprime k χ c hcop])
    n hn (fun _ _ ↦ trivial)

/-- **Exact infinite formal local Euler factor** in `PowerSeries R` for any normalized eigenform.
-/
theorem localEulerFactor_powerSeries_mul {k : ℕ+} {χ a lam : ℕ → R} (hχ1 : χ 1 = 1)
    (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 1) {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.C (a p) * PowerSeries.X +
        PowerSeries.C (χ p * (p : R) ^ ((k : ℕ) - 1)) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun r ↦ a (p ^ r)) = 1 := by
  have hfun : (fun r ↦ a (p ^ r)) =
      fun r ↦ heckePoly r (a p) (χ p * (p : R) ^ ((k : ℕ) - 1)) :=
    funext fun r ↦ heig.prime_pow_eq_heckePoly hχ1 hχmul ha1 hp r
  rw [hfun]; exact heckePoly_powerSeries_mul (a p) (χ p * (p : R) ^ ((k : ℕ) - 1))

/-- **Smooth-bounded positive integer set**: positive integers with prime factors in `S` and all
exponents `≤ E`. -/
@[expose] def smoothBounded (S : Finset ℕ) (E : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : S ↦ Finset.range (E + 1)).image
    (fun e : S → ℕ ↦ ∏ p : S, (p : ℕ) ^ e p)

private theorem finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) : (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]

private theorem factorization_prod_pow_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : S → ℕ) (q : ℕ) :
    (∏ p : S, (p : ℕ) ^ e p).factorization q = if hq : q ∈ S then e ⟨q, hq⟩ else 0 := by
  rw [Nat.factorization_prod (fun p _ ↦ pow_ne_zero _ (hS p.1 p.2).ne_zero), finsupp_sum_apply]
  have hterm : ∀ p : S, ((p : ℕ) ^ e p).factorization q =
      if (p : ℕ) = q then e p else 0 := fun p ↦ by
    rw [(hS p.1 p.2).factorization_pow, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hq : q ∈ S
  · simp only [hq, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · intro p _ hpne; exact ite_eq_right_iff.mpr fun h ↦ (hpne (Subtype.ext h)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hq, ↓reduceDIte]
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ (hq (h ▸ p.2)).elim

/-- Membership characterization of `smoothBounded S E` when every `p ∈ S` is prime. -/
theorem mem_smoothBounded_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E n : ℕ) :
    n ∈ smoothBounded S E ↔
      0 < n ∧ (∀ p ∈ n.primeFactors, p ∈ S) ∧ ∀ p ∈ S, n.factorization p ≤ E := by
  rw [smoothBounded, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    have hpos : 0 < ∏ p : S, (p : ℕ) ^ e p := Finset.prod_pos fun p _ ↦ pow_pos (hS p.1 p.2).pos _
    refine ⟨hpos, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · by_contra hqS
      have hqpos := Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).1
        (Nat.ne_of_gt hpos) (Nat.mem_primeFactors.mp hq).2.1
      rw [factorization_prod_pow_prime hS e q] at hqpos
      simp only [hqS, ↓reduceDIte] at hqpos; omega
    · rw [factorization_prod_pow_prime hS e q]; simp only [hq, ↓reduceDIte]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp he) ⟨q, hq⟩))
  · rintro ⟨hn, hsub, hle⟩
    refine ⟨fun p : S ↦ n.factorization p.1, Fintype.mem_piFinset.mpr fun p ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle p.1 p.2)), ?_⟩
    rw [Finset.prod_coe_sort S (fun p ↦ p ^ n.factorization p),
      ← Finset.prod_subset hsub fun p _ hpnot ↦ by
        rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero],
      ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)

/-- **Formal Euler-product truncation identity** for any coprime-multiplicative `a : ℕ → R`
(`a 1 = 1`) and completely multiplicative weight `w : ℕ → R` (`w 1 = 1`). -/
theorem eulerProduct_smoothBounded {a w : ℕ → R} (ha1 : a 1 = 1)
    (hamul : ∀ {m n : ℕ}, 0 < m → 0 < n → Nat.Coprime m n → a (m * n) = a m * a n)
    (hw1 : w 1 = 1) (hwmul : ∀ m n : ℕ, w (m * n) = w m * w n)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E : ℕ) :
    ∏ p ∈ S, (∑ r ∈ Finset.range (E + 1), a (p ^ r) * w p ^ r) =
      ∑ n ∈ smoothBounded S E, a n * w n := by
  have hw_pow : ∀ p r : ℕ, w (p ^ r) = w p ^ r := fun p r ↦ by
    induction r with | zero => simp [hw1] | succ r ih => rw [pow_succ, hwmul, ih, pow_succ]
  have hprod_eval : ∀ (T : Finset S) (e : S → ℕ),
      (∏ p ∈ T, a ((p : ℕ) ^ e p) * w (p : ℕ) ^ e p) =
        a (∏ p ∈ T, (p : ℕ) ^ e p) * w (∏ p ∈ T, (p : ℕ) ^ e p) := fun T e ↦ by
    classical
    induction T using Finset.induction_on with
    | empty => simp [ha1, hw1]
    | @insert p T hpT ih =>
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT, ih]
      have hcop : Nat.Coprime ((p : ℕ) ^ e p) (∏ q ∈ T, (q : ℕ) ^ e q) := by
        clear ih; induction T using Finset.induction_on with
        | empty => simp
        | @insert q U hqU ihU =>
          rw [Finset.prod_insert hqU]
          exact (((Nat.coprime_primes (hS p.1 p.2) (hS q.1 q.2)).mpr fun h ↦
            hpT (Subtype.ext h ▸ Finset.mem_insert_self q U)).pow _ _).mul_right
            (ihU fun h ↦ hpT (Finset.mem_insert_of_mem h))
      rw [hamul (pow_pos (hS p.1 p.2).pos _) (Finset.prod_pos fun q _ ↦ pow_pos (hS q.1 q.2).pos _)
        hcop, hwmul, hw_pow]; ring
  have hinj : Set.InjOn (fun e : S → ℕ ↦ ∏ p : S, (p : ℕ) ^ e p)
      (Fintype.piFinset fun _ : S ↦ Finset.range (E + 1) : Set (S → ℕ)) := fun e₁ _ e₂ _ heq ↦ by
    ext p; have h := congrArg (fun x : ℕ ↦ x.factorization p.1) heq
    rw [factorization_prod_pow_prime hS e₁ p.1, factorization_prod_pow_prime hS e₂ p.1] at h
    simpa [p.2] using h
  rw [← Finset.prod_coe_sort S (fun p ↦ ∑ r ∈ Finset.range (E + 1), a (p ^ r) * w p ^ r),
    Finset.prod_univ_sum, smoothBounded, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun e _ ↦ hprod_eval Finset.univ e

/-- **Complex Dirichlet-series Euler-product truncation** for `L(f, s) = ∑ a(n) n^{-s}` of a
normalized Hecke eigenform `a : ℕ → ℂ`. -/
theorem eulerProduct_complex_dirichlet {k : ℕ+} {χ a lam : ℕ → ℂ}
    (hχ1 : χ 1 = 1) (hχmul : ∀ x y : ℕ, χ (x * y) = χ x * χ y)
    (heig : IsHeckeEigenform k χ a lam) (ha1 : a 1 = 1)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E : ℕ) (s : ℂ) :
    (∏ p ∈ S, (∑ r ∈ Finset.range (E + 1), a (p ^ r) * ((p : ℂ) ^ (-s)) ^ r) =
      ∑ n ∈ smoothBounded S E, a n * (n : ℂ) ^ (-s)) ∧
    ∀ p : ℕ, p.Prime →
      (1 - a p * (p : ℂ) ^ (-s) +
          χ p * (p : ℂ) ^ ((k : ℕ) - 1) * ((p : ℂ) ^ (-s)) ^ 2) *
          (∑ r ∈ Finset.range (E + 1), a (p ^ r) * ((p : ℂ) ^ (-s)) ^ r) =
        1 - a (p ^ (E + 1)) * ((p : ℂ) ^ (-s)) ^ (E + 1) +
          χ p * (p : ℂ) ^ ((k : ℕ) - 1) * a (p ^ E) * ((p : ℂ) ^ (-s)) ^ (E + 2) := by
  constructor
  · have hwmul : ∀ m n : ℕ, ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := fun m n ↦
      by rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n]
         exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)
    exact eulerProduct_smoothBounded ha1
      (fun hm hn hmn ↦ heig.mul_coprime hχ1 (fun _ ↦ hχmul _ _) ha1 hm hn hmn)
      (by simp) hwmul hS E
  · intro p hp
    simp_rw [fun r ↦ heig.prime_pow_eq_heckePoly hχ1 hχmul ha1 hp r]
    exact heckePoly_euler_trunc E (a p) (χ p * (p : ℂ) ^ ((k : ℕ) - 1)) ((p : ℂ) ^ (-s))

end EigenformsAndEulerProducts

/-! ### 5. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/

section ConcreteRealizations

/-- Prime-eigenvalue table matching Ramanujan's weight-12 discriminant form `Δ` at `p = 2, 3, 5`. -/
@[expose] def ramanujanPrimeVal (p : ℕ) : ℤ :=
  if p = 2 then -24 else if p = 3 then 252 else if p = 5 then 4830 else 0

/-- Weight-12 normalized cuspidal Hecke eigenform model generated by `ramanujanPrimeVal`. -/
@[expose] def ramanujanTauModel : ℕ → ℤ :=
  eigenCoeffFromPrimes 12 (fun _ ↦ 1) ramanujanPrimeVal

/-- **Concrete Realization 1 (Weight-12 Ramanujan `τ` recurrence at `p = 2, 3, 5`)**. -/
theorem ramanujanTauModel_evals :
    IsHeckeEigenform 12 (fun _ : ℕ ↦ (1 : ℤ)) ramanujanTauModel ramanujanTauModel ∧
      ramanujanTauModel 1 = 1 ∧ ramanujanTauModel 2 = -24 ∧ ramanujanTauModel 3 = 252 ∧
      ramanujanTauModel 4 = -1472 ∧ ramanujanTauModel 5 = 4830 ∧ ramanujanTauModel 6 = -6048 ∧
      ramanujanTauModel 8 = 84480 ∧ ramanujanTauModel 9 = -113643 ∧
      ramanujanTauModel 10 = -115920 ∧ ramanujanTauModel 12 = -370944 ∧
      ramanujanTauModel 15 = 1217160 ∧ ramanujanTauModel 25 = -25499225 ∧
      (1 - PowerSeries.C (-24 : ℤ) * PowerSeries.X +
          PowerSeries.C (2048 : ℤ) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun r ↦ ramanujanTauModel (2 ^ r)) = 1 := by
  have heig : IsHeckeEigenform 12 (fun _ : ℕ ↦ (1 : ℤ)) ramanujanTauModel ramanujanTauModel :=
    isHeckeEigenform_eigenCoeffFromPrimes 12 ramanujanPrimeVal rfl (fun _ _ ↦ (mul_one 1).symm)
  have h1 : ramanujanTauModel 1 = 1 := eigenCoeffFromPrimes_one _ _ _
  have h2 : ramanujanTauModel 2 = -24 :=
    (eigenCoeffFromPrimes_prime 12 _ ramanujanPrimeVal Nat.prime_two).trans rfl
  have h3 : ramanujanTauModel 3 = 252 :=
    (eigenCoeffFromPrimes_prime 12 _ ramanujanPrimeVal Nat.prime_three).trans rfl
  have h5 : ramanujanTauModel 5 = 4830 :=
    (eigenCoeffFromPrimes_prime 12 _ ramanujanPrimeVal Nat.prime_five).trans rfl
  have hpp : ∀ {p : ℕ}, p.Prime → ∀ r : ℕ,
      ramanujanTauModel (p ^ r) = heckePoly r (ramanujanPrimeVal p) ((p : ℤ) ^ 11) := fun hp r ↦ by
    simpa [ramanujanTauModel] using
      eigenCoeffFromPrimes_prime_pow 12 (fun _ : ℕ ↦ (1 : ℤ)) ramanujanPrimeVal hp r
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      ramanujanTauModel (m * n) = ramanujanTauModel m * ramanujanTauModel n :=
    fun h ↦ eigenCoeffFromPrimes_mul_coprime 12 (fun _ : ℕ ↦ (1 : ℤ)) ramanujanPrimeVal h
  have h4 : ramanujanTauModel 4 = -1472 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, hpp Nat.prime_two 2]; norm_num [ramanujanPrimeVal, heckePoly]
  have heul := localEulerFactor_powerSeries_mul rfl (fun _ _ ↦ (mul_one 1).symm) heig h1
    Nat.prime_two
  rw [h2, show (1 : ℤ) * ((2 : ℕ) : ℤ) ^ (((12 : ℕ+) : ℕ) - 1) = (2048 : ℤ) by decide] at heul
  refine ⟨heig, h1, h2, h3, h4, h5,
    by rw [show (6 : ℕ) = 2 * 3 from rfl, hmul (by decide), h2, h3]; norm_num,
    by rw [show (8 : ℕ) = 2 ^ 3 from rfl, hpp Nat.prime_two 3]
       norm_num [ramanujanPrimeVal, heckePoly],
    by rw [show (9 : ℕ) = 3 ^ 2 from rfl, hpp Nat.prime_three 2]
       norm_num [ramanujanPrimeVal, heckePoly],
    by rw [show (10 : ℕ) = 2 * 5 from rfl, hmul (by decide), h2, h5]; norm_num,
    by rw [show (12 : ℕ) = 4 * 3 from rfl, hmul (by decide), h4, h3]; norm_num,
    by rw [show (15 : ℕ) = 3 * 5 from rfl, hmul (by decide), h3, h5]; norm_num,
    by rw [show (25 : ℕ) = 5 ^ 2 from rfl, hpp Nat.prime_five 2]
       norm_num [ramanujanPrimeVal, heckePoly], heul⟩

/-- Principal character modulo `N` extended by `0` off integers coprime to `N`. -/
@[expose] def principalCharMod (N : ℕ) (n : ℕ) : ℤ :=
  if Nat.Coprime n N then 1 else 0

/-- Complete multiplicativity of `principalCharMod N`. -/
theorem principalCharMod_mul (N m n : ℕ) :
    principalCharMod N (m * n) = principalCharMod N m * principalCharMod N n := by
  simp only [principalCharMod, Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

/-- Prime-eigenvalue table for the weight-2 level-11 newform `f_{11}` at `p = 2, 3, 5, 11`. -/
@[expose] def level11PrimeVal (p : ℕ) : ℤ :=
  if p = 2 then -2 else if p = 3 then -1 else if p = 5 then 1 else if p = 11 then 1 else 0

/-- Weight-2 level-11 normalized newform Fourier sequence model. -/
@[expose] def level11NewformModel : ℕ → ℤ :=
  eigenCoeffFromPrimes 2 (principalCharMod 11) level11PrimeVal

/-- **Concrete Realization 2 (Weight-2 level-11 newform, Euler factors, and ramification at 11)**.
-/
theorem weightTwoLevel11_evals :
    IsHeckeEigenform 2 (principalCharMod 11) level11NewformModel level11NewformModel ∧
      level11NewformModel 1 = 1 ∧ level11NewformModel 2 = -2 ∧ level11NewformModel 3 = -1 ∧
      level11NewformModel 4 = 2 ∧ level11NewformModel 6 = 2 ∧ level11NewformModel 8 = 0 ∧
      level11NewformModel 9 = -2 ∧ (∀ r : ℕ, level11NewformModel (11 ^ r) = 1) ∧
      level11NewformModel 22 = -2 ∧
      (1 - PowerSeries.C (-2 : ℤ) * PowerSeries.X + PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun r ↦ level11NewformModel (2 ^ r)) = 1 ∧
      (1 - PowerSeries.C (1 : ℤ) * PowerSeries.X) *
        PowerSeries.mk (fun r ↦ level11NewformModel (11 ^ r)) = 1 ∧
      ∏ p ∈ ({2, 3} : Finset ℕ),
          (∑ r ∈ Finset.range 3, level11NewformModel (p ^ r) * (1 : ℤ) ^ r) =
        ∑ n ∈ smoothBounded ({2, 3} : Finset ℕ) 2, level11NewformModel n * (1 : ℤ) := by
  have hχ1 : principalCharMod 11 1 = 1 := by simp [principalCharMod]
  have heig : IsHeckeEigenform 2 (principalCharMod 11) level11NewformModel level11NewformModel :=
    isHeckeEigenform_eigenCoeffFromPrimes 2 level11PrimeVal hχ1 (principalCharMod_mul 11)
  have h1 : level11NewformModel 1 = 1 := eigenCoeffFromPrimes_one _ _ _
  have h2 : level11NewformModel 2 = -2 :=
    (eigenCoeffFromPrimes_prime 2 _ level11PrimeVal Nat.prime_two).trans rfl
  have h3 : level11NewformModel 3 = -1 :=
    (eigenCoeffFromPrimes_prime 2 _ level11PrimeVal Nat.prime_three).trans rfl
  have h11p : Nat.Prime 11 := by decide
  have h11 : level11NewformModel 11 = 1 :=
    (eigenCoeffFromPrimes_prime 2 _ level11PrimeVal h11p).trans rfl
  have hc2 : principalCharMod 11 2 = 1 := by decide
  have hc3 : principalCharMod 11 3 = 1 := by decide
  have hc11 : principalCharMod 11 11 = 0 := by decide
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      level11NewformModel (m * n) = level11NewformModel m * level11NewformModel n :=
    fun h ↦ eigenCoeffFromPrimes_mul_coprime 2 (principalCharMod 11) level11PrimeVal h
  have hpp : ∀ {p : ℕ}, p.Prime → ∀ r : ℕ, level11NewformModel (p ^ r) =
      heckePoly r (level11PrimeVal p) (principalCharMod 11 p * (p : ℤ)) := fun hp r ↦ by
    simpa [level11NewformModel] using
      eigenCoeffFromPrimes_prime_pow 2 (principalCharMod 11) level11PrimeVal hp r
  have heul2 := localEulerFactor_powerSeries_mul hχ1 (principalCharMod_mul 11) heig h1
    Nat.prime_two
  rw [h2, hc2, show (1 : ℤ) * ((2 : ℕ) : ℤ) ^ (((2 : ℕ+) : ℕ) - 1) = (2 : ℤ) by decide] at heul2
  have heul11 := localEulerFactor_powerSeries_mul hχ1 (principalCharMod_mul 11) heig h1 h11p
  rw [h11, hc11, show (0 : ℤ) * ((11 : ℕ) : ℤ) ^ (((2 : ℕ+) : ℕ) - 1) = (0 : ℤ) by decide,
    map_zero, zero_mul, add_zero] at heul11
  have hS : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  refine ⟨heig, h1, h2, h3,
    by rw [show (4 : ℕ) = 2 ^ 2 from rfl, hpp Nat.prime_two 2, hc2]
       norm_num [level11PrimeVal, heckePoly],
    by rw [show (6 : ℕ) = 2 * 3 from rfl, hmul (by decide), h2, h3]; norm_num,
    by rw [show (8 : ℕ) = 2 ^ 3 from rfl, hpp Nat.prime_two 3, hc2]
       norm_num [level11PrimeVal, heckePoly],
    by rw [show (9 : ℕ) = 3 ^ 2 from rfl, hpp Nat.prime_three 2, hc3]
       norm_num [level11PrimeVal, heckePoly],
    fun r ↦ by
      rw [heig.prime_pow_of_char_zero hχ1 (principalCharMod_mul 11) h1 h11p hc11 r, h11, one_pow],
    by rw [show (22 : ℕ) = 2 * 11 from rfl, hmul (by decide), h2, h11]; norm_num, heul2, heul11,
    eulerProduct_smoothBounded (w := fun _ : ℕ ↦ (1 : ℤ)) h1
      (fun hm hn hmn ↦ heig.mul_coprime hχ1 (fun _ ↦ principalCharMod_mul 11 _ _) h1 hm hn hmn)
      rfl (fun _ _ ↦ (mul_one 1).symm) hS 2⟩

/-- Quadratic Dirichlet character `χ_{-4}` modulo `4`. -/
@[expose] def quadCharModFour (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Complete multiplicativity of `quadCharModFour`. -/
theorem quadCharModFour_mul (m n : ℕ) :
    quadCharModFour (m * n) = quadCharModFour m * quadCharModFour n := by
  rw [quadCharModFour, quadCharModFour, quadCharModFour, Nat.mul_mod]
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> rcases hn with k | k | k | k <;> rw [h, k] <;> decide

/-- Prime eigenvalues for a weight-2 eigenform with nebentypus `χ_{-4}`. -/
@[expose] def quadTwistPrimeVal (p : ℕ) : ℤ :=
  if p = 2 then 1 else if p = 3 then 2 else if p = 5 then -2 else 0

/-- Weight-2 `χ_{-4}`-twisted normalized eigenform model. -/
@[expose] def quadTwistModel : ℕ → ℤ :=
  eigenCoeffFromPrimes 2 quadCharModFour quadTwistPrimeVal

/-- **Concrete Realization 3 (Weight-2 quadratic Dirichlet twist `χ_{-4}`)**. -/
theorem weightTwoDirichletTwist_evals :
    IsHeckeEigenform 2 quadCharModFour quadTwistModel quadTwistModel ∧
      quadTwistModel 2 = 1 ∧ quadTwistModel 4 = 1 ∧ quadTwistModel 3 = 2 ∧
      quadTwistModel 9 = 7 ∧ quadTwistModel 5 = -2 ∧ quadTwistModel 25 = -1 ∧
      quadTwistModel 15 = -4 ∧
      (1 - PowerSeries.C (2 : ℤ) * PowerSeries.X + PowerSeries.C (-3 : ℤ) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun r ↦ quadTwistModel (3 ^ r)) = 1 := by
  have hχ1 : quadCharModFour 1 = 1 := rfl
  have heig : IsHeckeEigenform 2 quadCharModFour quadTwistModel quadTwistModel :=
    isHeckeEigenform_eigenCoeffFromPrimes 2 quadTwistPrimeVal hχ1 quadCharModFour_mul
  have h1 : quadTwistModel 1 = 1 := eigenCoeffFromPrimes_one _ _ _
  have h2 : quadTwistModel 2 = 1 :=
    (eigenCoeffFromPrimes_prime 2 _ quadTwistPrimeVal Nat.prime_two).trans rfl
  have h3 : quadTwistModel 3 = 2 :=
    (eigenCoeffFromPrimes_prime 2 _ quadTwistPrimeVal Nat.prime_three).trans rfl
  have h5 : quadTwistModel 5 = -2 :=
    (eigenCoeffFromPrimes_prime 2 _ quadTwistPrimeVal Nat.prime_five).trans rfl
  have hpp : ∀ {p : ℕ}, p.Prime → ∀ r : ℕ, quadTwistModel (p ^ r) =
      heckePoly r (quadTwistPrimeVal p) (quadCharModFour p * (p : ℤ)) := fun hp r ↦ by
    simpa [quadTwistModel] using
      eigenCoeffFromPrimes_prime_pow 2 quadCharModFour quadTwistPrimeVal hp r
  have heul3 := localEulerFactor_powerSeries_mul hχ1 quadCharModFour_mul heig h1 Nat.prime_three
  have hc3 : quadCharModFour 3 = -1 := rfl
  rw [h3, hc3, show (-1 : ℤ) * ((3 : ℕ) : ℤ) ^ (((2 : ℕ+) : ℕ) - 1) = (-3 : ℤ) by decide] at heul3
  refine ⟨heig, h2,
    by rw [show (4 : ℕ) = 2 ^ 2 from rfl, hpp Nat.prime_two 2]
       norm_num [quadTwistPrimeVal, quadCharModFour, heckePoly], h3,
    by rw [show (9 : ℕ) = 3 ^ 2 from rfl, hpp Nat.prime_three 2]
       norm_num [quadTwistPrimeVal, quadCharModFour, heckePoly], h5,
    by rw [show (25 : ℕ) = 5 ^ 2 from rfl, hpp Nat.prime_five 2]
       norm_num [quadTwistPrimeVal, quadCharModFour, heckePoly],
    by have h := eigenCoeffFromPrimes_mul_coprime 2 quadCharModFour quadTwistPrimeVal
         (m := 3) (n := 5) (by decide)
       change quadTwistModel 15 = quadTwistModel 3 * quadTwistModel 5 at h
       rw [h, h3, h5]; norm_num, heul3⟩

/-- **Concrete Realization 4 (Level-ramified prime-power operators at `N = 6`, `p = 2, 3`)**. -/
theorem ramifiedLevelSix_prime_pow :
    (∀ r : ℕ, heckeFourierOp 2 (principalCharMod 6) (2 ^ r) =
      heckeFourierOp 2 (principalCharMod 6) 2 ^ r) ∧
    (∀ r : ℕ, heckeFourierOp 2 (principalCharMod 6) (3 ^ r) =
      heckeFourierOp 2 (principalCharMod 6) 3 ^ r) ∧
    let c : ℕ → ℤ := fun p ↦ if p = 2 then 1 else if p = 3 then -1 else 0
    let f := eigenCoeffFromPrimes 2 (principalCharMod 6) c
    IsHeckeEigenform 2 (principalCharMod 6) f f ∧
      f 4 = 1 ∧ f 9 = 1 ∧ f 12 = -1 ∧ f 36 = 1 := by
  have hχ1 : principalCharMod 6 1 = 1 := by decide
  have hc2 : principalCharMod 6 2 = 0 := by decide
  have hc3 : principalCharMod 6 3 = 0 := by decide
  refine ⟨fun r ↦ heckeFourierOp_prime_pow_of_char_zero 2 hχ1 (principalCharMod_mul 6)
      Nat.prime_two hc2 r,
    fun r ↦ heckeFourierOp_prime_pow_of_char_zero 2 hχ1 (principalCharMod_mul 6)
      Nat.prime_three hc3 r, ?_⟩
  intro c f
  have heig : IsHeckeEigenform 2 (principalCharMod 6) f f :=
    isHeckeEigenform_eigenCoeffFromPrimes 2 c hχ1 (principalCharMod_mul 6)
  have h1 : f 1 = 1 := eigenCoeffFromPrimes_one _ _ _
  have h2 : f 2 = 1 := (eigenCoeffFromPrimes_prime 2 (principalCharMod 6) c Nat.prime_two).trans rfl
  have h3 : f 3 = -1 :=
    (eigenCoeffFromPrimes_prime 2 (principalCharMod 6) c Nat.prime_three).trans rfl
  have h4 : f 4 = 1 := by
    have h := heig.prime_pow_of_char_zero hχ1 (principalCharMod_mul 6) h1 Nat.prime_two hc2 2
    rw [show (2 ^ 2 : ℕ) = 4 from rfl, h2] at h; norm_num at h; exact h
  have h9 : f 9 = 1 := by
    have h := heig.prime_pow_of_char_zero hχ1 (principalCharMod_mul 6) h1 Nat.prime_three hc3 2
    rw [show (3 ^ 2 : ℕ) = 9 from rfl, h3] at h; norm_num at h; exact h
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n :=
    fun h ↦ eigenCoeffFromPrimes_mul_coprime 2 (principalCharMod 6) c h
  exact ⟨heig, h4, h9,
    by rw [show (12 : ℕ) = 4 * 3 from rfl, hmul (by decide), h4, h3]; norm_num,
    by rw [show (36 : ℕ) = 4 * 9 from rfl, hmul (by decide), h4, h9]; norm_num⟩

/-- **Sharp Counterexample 1 (Non-coprime `m = n = 2` breaks `T_{m n} = T_m T_n`)**. -/
theorem noncoprime_hecke_mul_counterexample :
    heckeFourierOp 2 (fun _ : ℕ ↦ (1 : ℤ)) (2 * 2) ≠
      heckeFourierOp 2 (fun _ : ℕ ↦ (1 : ℤ)) 2 * heckeFourierOp 2 (fun _ : ℕ ↦ (1 : ℤ)) 2 ∧
    ramanujanTauModel (2 * 2) ≠ ramanujanTauModel 2 * ramanujanTauModel 2 := by
  constructor
  · intro heq
    let δ : ℕ → ℤ := fun m ↦ if m = 1 then 1 else 0
    have h := congrFun (congrArg (fun f : Module.End ℤ (ℕ → ℤ) ↦ f δ) heq) 1
    rw [mul_apply_eq_comp, heckeFourierOp_apply_one, one_mul,
      heckeFourierOp_prime_apply 2 (χ := fun _ : ℕ ↦ (1 : ℤ)) rfl Nat.prime_two,
      heckeFourierOp_prime_apply 2 (χ := fun _ : ℕ ↦ (1 : ℤ)) rfl Nat.prime_two] at h
    norm_num [δ] at h
  · have h := ramanujanTauModel_evals
    rw [show (2 * 2 : ℕ) = 4 from rfl, h.2.2.2.2.1, h.2.2.1]; norm_num

/-- **Sharp Counterexample 2 (Non-normalized eigenform `a(1) = 0` forces `a(n) = 0` for `n ≥ 1`)**.
-/
theorem nonnormalized_eigenform_zero_counterexample :
    let a : ℕ → ℤ := fun m ↦ if m = 0 then 1 else 0
    let lam : ℕ → ℤ := fun n ↦ ∑ d ∈ n.divisors, (d : ℤ)
    a ≠ 0 ∧ a 1 = 0 ∧ IsHeckeEigenform 2 (fun _ : ℕ ↦ (1 : ℤ)) a lam ∧
      (∀ n : ℕ, 0 < n → a n = 0) ∧ a 2 ≠ lam 2 ∧
      ∀ (b μ : ℕ → ℤ), IsHeckeEigenform 2 (fun _ : ℕ ↦ (1 : ℤ)) b μ →
        b 0 = 0 → b 1 = 0 → b = 0 := by
  intro a lam
  have heig : IsHeckeEigenform 2 (fun _ : ℕ ↦ (1 : ℤ)) a lam := fun n hn ↦ by
    ext m; rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [heckeFourierOp_apply_zero, a, lam]
    · rw [heckeFourierOp_apply, Pi.smul_apply, smul_eq_mul,
        show a m = 0 from ite_eq_right_iff.mpr fun h ↦ (Nat.ne_of_gt hm h).elim, mul_zero]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hsq : d ^ 2 ∣ m * n := by
        rw [sq]; exact mul_dvd_mul ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left m n))
          ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right m n))
      have hq := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hm hn) hsq)
        (pow_pos (Nat.pos_of_mem_divisors hd) 2)
      rw [show a (m * n / d ^ 2) = 0 from ite_eq_right_iff.mpr fun h ↦ (Nat.ne_of_gt hq h).elim,
        mul_zero]
  exact ⟨fun h ↦ by have := congrFun h 0; norm_num [a] at this, rfl, heig,
    fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ (Nat.ne_of_gt hn h).elim,
    by rw [show lam 2 = 3 by simp [lam, Nat.prime_two.divisors]]; norm_num [a],
    fun b μ hb hb0 hb1 ↦ hb.eq_zero_of_cuspidal_one_eq_zero (χ := fun _ : ℕ ↦ (1 : ℤ)) rfl hb0 hb1⟩

/-- **Sharp Counterexample 3 (Wrong weight `k'` breaks the prime-power recursion)**. -/
theorem wrong_weight_prime_pow_counterexample :
    (∀ k' : ℕ+, k' ≠ 12 →
      ramanujanTauModel 4 ≠
        ramanujanTauModel 2 * ramanujanTauModel 2 -
          (2 : ℤ) ^ ((k' : ℕ) - 1) * ramanujanTauModel 1) ∧
    ramanujanTauModel 4 ≠
      ramanujanTauModel 2 * ramanujanTauModel 2 - (2 : ℤ) ^ (2 - 1) * ramanujanTauModel 1 := by
  have h := ramanujanTauModel_evals
  refine ⟨fun k' hk12 heq ↦ ?_, ?_⟩
  · rw [h.2.1, h.2.2.1, h.2.2.2.2.1] at heq
    have hpow : (2 : ℤ) ^ ((k' : ℕ) - 1) = (2 : ℤ) ^ 11 := by linarith
    have hnat : (2 : ℕ) ^ ((k' : ℕ) - 1) = (2 : ℕ) ^ 11 := by exact_mod_cast hpow
    have hinj : (k' : ℕ) - 1 = 11 := Nat.pow_right_injective (by decide : 2 ≤ 2) hnat
    have hk1 : 1 ≤ (k' : ℕ) := k'.pos
    exact hk12 (PNat.eq (show (k' : ℕ) = 12 by omega))
  · rw [h.2.1, h.2.2.1, h.2.2.2.2.1]; norm_num

end ConcreteRealizations

end PaperLib.NumberTheory.Automorphic.HeckeRingOperators
