/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.HeckeRing.Degree
public import TauCeti.NumberTheory.HeckeRing.GL2.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite

import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import TauCeti.NumberTheory.HeckeRing.GL2.Recurrence

/-!
# Global Multiplication Table and Rational Generating Series for `GL₂` and `Γ₀(N)`

This module develops the global multiplicative structure and formal prime-power generating series of
the integral Hecke rings of `GL₂(ℚ)` at level one (`IntegralHeckeRing 2`) and congruence level
`Γ₀(N)` (`𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ`), building directly on the local coset,
degree, and recurrence foundations in `TauCeti.NumberTheory.HeckeRing.GL2`. All results are proved
unconditionally under standard Lean axioms.

1. **Level-one scalar operators**: multiplicativity `heckeTScalar (a * b) = heckeTScalar a *
   heckeTScalar b`, the bundled homomorphism `PaperLib.HeckeRing.GL2.heckeTScalarMonoidWithZeroHom`,
   commutativity of `IntegralHeckeRing 2` and centrality of scalars, and the degree evaluation
   `deg (heckeTScalar c) = if c = 0 then 0 else 1`.
2. **Unconditional global multiplication table, divisor-sum identity, and subring generation**:
   Shimura's global multiplication formula for all `m, n : ℕ`, the multiplicative arithmetic
   function `PaperLib.HeckeRing.GL2.heckeTArithFun`, the Ramanujan–Busche–Gegenbauer divisor-sum
   identity for `σ₁` obtained by pushing forward along `LeftCosetModule.deg`, and generation of
   `IntegralHeckeRing 2` as a ring by `{T(p), T(p, p) | p prime}`.
3. **Rational prime-power generating series at level one**: the formal power series
   `PaperLib.HeckeRing.GL2.heckeTPrimePowerSeries` and quadratic Euler denominator
   `PaperLib.HeckeRing.GL2.heckeTEulerDenom`, their two-sided inverse identity
   `D_p(X) F_p(X) = 1 = F_p(X) D_p(X)` for prime `p`, the bundled unit
   `PaperLib.HeckeRing.GL2.heckeTEulerDenomUnit`, and the degree pushforward identity for
   `∑ σ₁(p^k) X^k` in `ℤ⟦X⟧`.
4. **Rational prime-power generating series at level `Γ₀(N)`**:
   `PaperLib.HeckeRing.GL2.heckeTGamma0PrimePowerSeries` and
   `PaperLib.HeckeRing.GL2.heckeTGamma0EulerDenom` for `N ≥ 1` and arbitrary `p : ℕ`, unconditional
   two-sided invertibility, identification of coefficients with `heckeTCompositeGamma0 N (p ^ k)` at
   prime `p`, bad-prime degeneration to `1 - T_N^gen(p) X` when `¬ Nat.Coprime p N`, and concrete
   nontriviality and good-vs-bad prime separation examples.

## Main definitions

* `PaperLib.HeckeRing.GL2.heckeTScalarMonoidWithZeroHom`: `c ↦ T(c, c)` as
  `ℕ →*₀ IntegralHeckeRing 2`.
* `PaperLib.HeckeRing.GL2.heckeTArithFun`: Shimura's `T(m)` as an
  `ArithmeticFunction (IntegralHeckeRing 2)`.
* `PaperLib.HeckeRing.GL2.heckeTPrimePowerSeries`,
  `PaperLib.HeckeRing.GL2.heckeTEulerDenom`, `PaperLib.HeckeRing.GL2.heckeTEulerDenomUnit`:
  level-one prime-power generating series, quadratic Euler denominator, and bundled unit in
  `(PowerSeries (IntegralHeckeRing 2))ˣ`.
* `PaperLib.HeckeRing.GL2.heckeTGamma0PrimePowerSeries`,
  `PaperLib.HeckeRing.GL2.heckeTGamma0EulerDenom`,
  `PaperLib.HeckeRing.GL2.heckeTGamma0EulerDenomUnit`: level-`Γ₀(N)` prime-power generating
  series, quadratic Euler denominator, and bundled unit.

## Main results

* `PaperLib.HeckeRing.GL2.heckeTScalar_mul`: `T(ab, ab) = T(a, a) * T(b, b)` for all `a, b : ℕ`.
* `PaperLib.HeckeRing.GL2.mul_comm_integralHeckeRing_two`,
  `PaperLib.HeckeRing.GL2.heckeTScalar_comm`: commutativity of `IntegralHeckeRing 2` and
  centrality `Commute (heckeTScalar c) f`.
* `PaperLib.HeckeRing.GL2.deg_heckeTScalar`: `deg (T(c, c)) = if c = 0 then 0 else 1`.
* `PaperLib.HeckeRing.GL2.heckeT_mul_eq_sum_divisors_gcd`: unconditional level-one global
  multiplication table `T(m) * T(n) = ∑ d ∈ (gcd m n).divisors, d • (T(d, d) * T(m * n / d ^ 2))`.
* `PaperLib.HeckeRing.GL2.isMultiplicative_heckeTArithFun`: multiplicativity of `heckeTArithFun`.
* `PaperLib.HeckeRing.GL2.sigma_one_mul_eq_sum_divisors_gcd`,
  `PaperLib.HeckeRing.GL2.sigma_one_mul_eq_sum_divisors_gcd_nat`: divisor-sum product identity
  for `σ₁`.
* `PaperLib.HeckeRing.GL2.heckeT_mem_of_forall_prime_dvd`,
  `PaperLib.HeckeRing.GL2.heckeTDiag_mem_of_forall_prime_dvd`,
  `PaperLib.HeckeRing.GL2.closure_heckeT_prime_heckeTScalar_prime_eq_top`: subring membership and
  global generation of `IntegralHeckeRing 2` by prime operators `T(p)` and `T(p, p)`.
* `PaperLib.HeckeRing.GL2.heckeTEulerDenom_mul_heckeTPrimePowerSeries`,
  `PaperLib.HeckeRing.GL2.heckeTPrimePowerSeries_mul_heckeTEulerDenom`,
  `PaperLib.HeckeRing.GL2.euler_denom_mul_sigma_one_prime_pow_series`: rational generating-series
  identities in `PowerSeries (IntegralHeckeRing 2)` and `PowerSeries ℤ`.
* `PaperLib.HeckeRing.GL2.heckeTGamma0EulerDenom_mul_heckeTGamma0PrimePowerSeries`,
  `PaperLib.HeckeRing.GL2.heckeTGamma0PrimePowerSeries_mul_heckeTGamma0EulerDenom`,
  `PaperLib.HeckeRing.GL2.coeff_heckeTGamma0PrimePowerSeries_of_prime`,
  `PaperLib.HeckeRing.GL2.heckeTGamma0EulerDenom_of_not_coprime`,
  `PaperLib.HeckeRing.GL2.coeff_heckeTGamma0PrimePowerSeries_of_not_coprime`: unconditional inverse
  identity, prime-coefficient identification, and bad-prime linear degeneration at level `Γ₀(N)`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971]
  (1971), Publications of the Mathematical Society of Japan 11, Iwanami Shoten Publishers /
  Princeton University Press, Chapter 3 (§§3.2–3.3, Proposition 3.8 and Theorem 3.24), MR314766.
* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005] (2005),
  Graduate Texts in Mathematics 228, Springer-Verlag, Berlin, Chapter 5 (§§5.2–5.3,
  Propositions 5.2.1–5.3.2), ISBN 0-387-23229-X, Zbl 1062.11022.

## Tags

hecke ring, modular forms, generating series, euler factor, divisor sum
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup Finset HeckeRing HeckeRing.GLn
  HeckeRing.GL2
open scoped ArithmeticFunction.sigma MatrixGroups HeckeCosetModule

namespace PaperLib.HeckeRing.GL2

/-! ### Multiplicativity, centrality, and degree of level-one scalar operators -/

/-- Multiplicativity of the level-one scalar Hecke operators: `T(ab, ab) = T(a, a) * T(b, b)` for
all `a, b : ℕ`, including when `a = 0` or `b = 0`. -/
theorem heckeTScalar_mul (a b : ℕ) :
    heckeTScalar (a * b) = heckeTScalar a * heckeTScalar b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [heckeTScalar_of_pos (Nat.mul_pos ha hb), heckeTScalar_of_pos ha, heckeTScalar_of_pos hb,
    diagElem_const_mul 2 a ha (fun _ ↦ b) (fun _ ↦ hb)]
  exact congrArg diagElem (funext fun _ ↦ rfl)

/-- The level-one scalar operator map `c ↦ T(c, c)` bundled as a monoid-with-zero homomorphism
`ℕ →*₀ IntegralHeckeRing 2`. -/
noncomputable def heckeTScalarMonoidWithZeroHom : ℕ →*₀ IntegralHeckeRing 2 where
  toFun := heckeTScalar
  map_zero' := heckeTScalar_zero
  map_one' := heckeTScalar_one
  map_mul' := heckeTScalar_mul

/-- Evaluating `heckeTScalarMonoidWithZeroHom` at `c : ℕ` returns `heckeTScalar c`. -/
@[simp, grind =]
lemma heckeTScalarMonoidWithZeroHom_apply (c : ℕ) :
    heckeTScalarMonoidWithZeroHom c = heckeTScalar c := by
  rfl

/-- Powers of the level-one scalar operator agree with scalar operators at powers for all
`c, k : ℕ`. -/
lemma heckeTScalar_pow_eq (c k : ℕ) : heckeTScalar (c ^ k) = heckeTScalar c ^ k := by
  simpa using map_pow heckeTScalarMonoidWithZeroHom c k

/-- Multiplication in the integral `GL₂` Hecke ring `IntegralHeckeRing 2` is commutative, as the
transpose anti-involution fixes every double coset. -/
theorem mul_comm_integralHeckeRing_two (f g : IntegralHeckeRing 2) : f * g = g * f :=
  HeckeCosetModule.mul_comm_of_antiInvolution ℤ (transposeAntiInvolution 2)
    (transposeAntiInvolution_onHeckeCoset_eq_self 2) f g

/-- Every level-one scalar Hecke operator `T(c, c)` commutes with every element of
`IntegralHeckeRing 2`. -/
theorem heckeTScalar_comm (c : ℕ) (f : IntegralHeckeRing 2) : Commute (heckeTScalar c) f :=
  mul_comm_integralHeckeRing_two (heckeTScalar c) f

/-- For `0 < c`, the level-one scalar Hecke operator `T(c, c)` has degree `1`. -/
@[scoped simp]
theorem deg_heckeTScalar_of_pos {c : ℕ} (hc : 0 < c) :
    LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ (heckeTScalar c) = 1 := by
  rw [heckeTScalar_of_pos hc, diagElem_def, LeftCosetModule.deg_single,
    degree_diagCoset_const 2 c, one_smul]

-- Deliberately not `@[simp]`: `heckeTScalar_zero` and `map_zero` already reduce the LHS to `0`, so
-- tagging this lemma would violate `simpNF`.
/-- At `c = 0`, the level-one scalar Hecke operator vanishes and hence has degree `0`. -/
theorem deg_heckeTScalar_zero :
    LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ (heckeTScalar 0) = 0 := by
  simp

/-- Complete degree formula for level-one scalar Hecke operators: `0` at `c = 0` and `1` for
`c ≠ 0`. -/
theorem deg_heckeTScalar (c : ℕ) :
    LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ (heckeTScalar c) = if c = 0 then 0 else 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · simp [hc.ne', deg_heckeTScalar_of_pos hc]

/-! ### Global multiplication table, divisor-sum identity, and subring generation -/

private lemma primePowerProd_eq_of_coprime_mul
    (f : ℕ → ℕ → IntegralHeckeRing 2) (g : ℕ → IntegralHeckeRing 2)
    (hg1 : g 1 = 1)
    (hpow : ∀ {p k : ℕ}, p.Prime → k ≠ 0 → f p k = g (p ^ k))
    (hcop : ∀ a b : ℕ, a.Coprime b → g (a * b) = g a * g b)
    {m : ℕ} (hm : m ≠ 0) :
    TauCeti.Nat.primePowerProd f m = g m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm
  | one => rw [TauCeti.Nat.primePowerProd_one, hg1]
  | prime_pow p k hp hk =>
    rw [TauCeti.Nat.primePowerProd_prime_pow f hp hk.ne', hpow hp hk.ne']
  | coprime a b ha hb hab iha ihb =>
    rw [TauCeti.Nat.primePowerProd_mul_of_coprime f hab
        (fun _ _ _ _ _ ↦ mul_comm_integralHeckeRing_two _ _),
      iha (Nat.zero_lt_of_lt ha).ne', ihb (Nat.zero_lt_of_lt hb).ne', hcop a b hab]

/-- Unconditional global multiplication table in `IntegralHeckeRing 2`: for all `m, n : ℕ`
(including `m = 0` or `n = 0`),
`T(m) * T(n) = ∑ d ∈ (Nat.gcd m n).divisors, (d : ℤ) • (T(d, d) * T(m * n / d ^ 2))`. -/
theorem heckeT_mul_eq_sum_divisors_gcd (m n : ℕ) :
    heckeT m * heckeT n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℤ) • (heckeTScalar d * heckeT (m * n / d ^ 2)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- Step 1: Equip `IntegralHeckeRing 2` with its ambient `CommSemiring` and rewrite `heckeT` /
  -- `heckeTScalar` via `TauCeti.Nat.primePowerProd`.
  let : CommSemiring (IntegralHeckeRing 2) :=
    { (inferInstance : Semiring (IntegralHeckeRing 2)) with
      mul_comm := mul_comm_integralHeckeRing_two }
  have hprod_T : ∀ {k : ℕ}, k ≠ 0 →
      TauCeti.Nat.primePowerProd (fun p v ↦ heckeT (p ^ v)) k = heckeT k :=
    primePowerProd_eq_of_coprime_mul _ heckeT heckeT_one (fun _ _ ↦ rfl)
      (fun a b hab ↦ (heckeT_mul_of_coprime a b hab).symm)
  have hprod_S : ∀ {k : ℕ}, k ≠ 0 →
      TauCeti.Nat.primePowerProd (fun p v ↦ heckeTScalar p ^ v) k = heckeTScalar k :=
    primePowerProd_eq_of_coprime_mul _ heckeTScalar heckeTScalar_one
      (fun _ _ ↦ (heckeTScalar_pow_eq _ _).symm) (fun a b _ ↦ heckeTScalar_mul a b)
  have hsum :
      ∑ d ∈ (Nat.gcd m n).divisors,
          (d : ℤ) • (heckeTScalar d * heckeT (m * n / d ^ 2)) =
        ∑ d ∈ (Nat.gcd m n).divisors,
          d • (TauCeti.Nat.primePowerProd (fun p k ↦ heckeTScalar p ^ k) d *
            TauCeti.Nat.primePowerProd (fun p k ↦ heckeT (p ^ k)) (m * n / d ^ 2)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd_mn : d ^ 2 ∣ m * n := by
      rw [sq]
      exact Nat.mul_dvd_mul ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m n))
        ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right m n))
    have hq_ne : m * n / d ^ 2 ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
        hd_dvd_mn) (pow_pos hd_pos 2)).ne'
    rw [hprod_S hd_pos.ne', hprod_T hq_ne, natCast_zsmul]
  -- Step 2: Reduce to the prime-power multiplication table.
  rw [← hprod_T hm, ← hprod_T hn, hsum]
  refine TauCeti.Nat.primePowerProd_mul_eq_sum_divisors_gcd _ _ (fun p hp r s hrs ↦ ?_) hm hn
  have hD : ∀ v : ℕ, TauCeti.Nat.primePowerProd (fun q w ↦ heckeT (q ^ w)) (p ^ v) =
      heckeT (p ^ v) := fun v ↦ hprod_T (pow_pos hp.pos v).ne'
  have hS : ∀ v : ℕ, TauCeti.Nat.primePowerProd (fun q w ↦ heckeTScalar q ^ w) (p ^ v) =
      heckeTScalar p ^ v := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact TauCeti.Nat.primePowerProd_prime_pow (fun q w ↦ heckeTScalar q ^ w) hp hv
  simp only [hD, hS]
  refine (heckeT_prime_pow_mul p hp r s hrs).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Nat.cast_pow, natCast_zsmul]

/-- Shimura's level-one Hecke operator `m ↦ T(m)` bundled as an `IntegralHeckeRing 2`-valued
arithmetic function (`T(0) = 0`). -/
noncomputable def heckeTArithFun : ArithmeticFunction (IntegralHeckeRing 2) where
  toFun := heckeT
  map_zero' := heckeT_zero

/-- Evaluating `heckeTArithFun` at `m : ℕ` returns the level-one Hecke operator `heckeT m`. -/
@[simp, grind =]
lemma heckeTArithFun_apply (m : ℕ) : heckeTArithFun m = heckeT m := by
  rfl

/-- The level-one Hecke arithmetic function `m ↦ T(m)` is multiplicative: `T(1) = 1` and
`T(m * n) = T(m) * T(n)` for coprime `m` and `n`. -/
theorem isMultiplicative_heckeTArithFun : heckeTArithFun.IsMultiplicative :=
  ⟨by simp, fun hcop ↦ by simp [heckeT_mul_of_coprime _ _ hcop]⟩

/-- The `ℤ`-valued Ramanujan–Busche–Gegenbauer divisor-sum identity for `σ₁`, deduced by applying
the degree ring homomorphism `LeftCosetModule.deg` to `heckeT_mul_eq_sum_divisors_gcd`. -/
theorem sigma_one_mul_eq_sum_divisors_gcd (m n : ℕ) :
    (ArithmeticFunction.sigma 1 m : ℤ) * ArithmeticFunction.sigma 1 n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℤ) * (ArithmeticFunction.sigma 1 (m * n / d ^ 2) : ℤ) := by
  have h := congrArg (LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ)
    (heckeT_mul_eq_sum_divisors_gcd m n)
  rw [map_mul, deg_heckeT, deg_heckeT, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun d hd ↦ ?_)
  rw [map_zsmul, map_mul, deg_heckeTScalar_of_pos (Nat.pos_of_mem_divisors hd), deg_heckeT,
    one_mul, smul_eq_mul]

/-- The `ℕ`-valued Ramanujan–Busche–Gegenbauer divisor-sum identity for `σ₁` across all
`m, n : ℕ`. -/
theorem sigma_one_mul_eq_sum_divisors_gcd_nat (m n : ℕ) :
    ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n =
      ∑ d ∈ (Nat.gcd m n).divisors, d * ArithmeticFunction.sigma 1 (m * n / d ^ 2) := by
  exact_mod_cast sigma_one_mul_eq_sum_divisors_gcd m n

private lemma heckeT_prime_pow_mem {S : Subring (IntegralHeckeRing 2)} {p : ℕ} (hp : p.Prime)
    (hpT : heckeT p ∈ S) (hps : heckeTScalar p ∈ S) (k : ℕ) :
    heckeT (p ^ k) ∈ S := by
  induction k using Nat.twoStepInduction with
  | zero => rw [pow_zero, heckeT_one]; exact S.one_mem
  | one => rwa [pow_one]
  | more r ih0 ih1 =>
    have hrec := heckeT_prime_pow_recurrence p hp (r + 1) (Nat.succ_pos r)
    rw [show r + 1 + 1 = r + 2 by omega, Nat.add_sub_cancel] at hrec
    rw [hrec]
    exact S.sub_mem (S.mul_mem hpT ih1) (S.zsmul_mem (S.mul_mem hps ih0) _)

/-- If a subring `S` of `IntegralHeckeRing 2` contains `T(p)` and `T(p, p)` for every prime
`p ∣ m`, then `T(m) ∈ S`. -/
theorem heckeT_mem_of_forall_prime_dvd {S : Subring (IntegralHeckeRing 2)} {m : ℕ}
    (hT : ∀ p : ℕ, p.Prime → p ∣ m → heckeT p ∈ S)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → heckeTScalar p ∈ S) :
    heckeT m ∈ S := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => rw [heckeT_zero]; exact S.zero_mem
  | one => rw [heckeT_one]; exact S.one_mem
  | prime_pow p k hp hk =>
    have hpm : p ∣ p ^ k := dvd_pow_self p hk.ne'
    exact heckeT_prime_pow_mem hp (hT p hp hpm) (hs p hp hpm) k
  | coprime a b _ _ hab iha ihb =>
    rw [← heckeT_mul_of_coprime a b hab]
    exact S.mul_mem
      (iha (fun p hp hp_dvd ↦ hT p hp (hp_dvd.mul_right b))
        (fun p hp hp_dvd ↦ hs p hp (hp_dvd.mul_right b)))
      (ihb (fun p hp hp_dvd ↦ hT p hp (hp_dvd.mul_left a))
        (fun p hp hp_dvd ↦ hs p hp (hp_dvd.mul_left a)))

private lemma heckeTDiag_prime_pow_mem {S : Subring (IntegralHeckeRing 2)} {p k a : ℕ}
    (hp : p.Prime) (hpT : heckeT p ∈ S) (hps : heckeTScalar p ∈ S) :
    heckeTDiag a (p ^ k) ∈ S := by
  by_cases hcond : 0 < a ∧ 0 < p ^ k ∧ a ∣ p ^ k
  swap
  · rw [heckeTDiag_eq_zero hcond]
    exact S.zero_mem
  obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hcond.2.2
  have hsplit : heckeTDiag (p ^ i) (p ^ k) =
      heckeTScalar p ^ i * heckeTDiag 1 (p ^ (k - i)) := by
    have hmul := (heckeTScalar_mul_heckeTDiag (p ^ i) 1 (p ^ (k - i))).symm
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hik, heckeTScalar_pow_eq] at hmul
    exact hmul
  rw [hsplit]
  refine S.mul_mem (S.pow_mem hps i) ?_
  set m := k - i
  rcases m with _ | _ | r
  · rw [pow_zero, heckeTDiag_one_one]
    exact S.one_mem
  · rw [pow_one, ← heckeT_prime p hp]
    exact hpT
  · rw [heckeTDiag_one_prime_pow_eq p hp (r + 2) (by omega)]
    exact S.sub_mem (heckeT_prime_pow_mem hp hpT hps (r + 2))
      (S.mul_mem hps (heckeT_prime_pow_mem hp hpT hps _))

/-- If a subring `S` of `IntegralHeckeRing 2` contains `T(p)` and `T(p, p)` for every prime
`p ∣ d`, then `T(a, d) ∈ S`. -/
theorem heckeTDiag_mem_of_forall_prime_dvd {S : Subring (IntegralHeckeRing 2)} {a d : ℕ}
    (hT : ∀ p : ℕ, p.Prime → p ∣ d → heckeT p ∈ S)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → heckeTScalar p ∈ S) :
    heckeTDiag a d ∈ S := by
  induction d using Nat.recOnPosPrimePosCoprime generalizing a with
  | zero =>
    rw [heckeTDiag_eq_zero (by simp)]
    exact S.zero_mem
  | one =>
    by_cases ha1 : a = 1
    · subst ha1
      rw [heckeTDiag_one_one]
      exact S.one_mem
    · rw [heckeTDiag_eq_zero (fun h ↦ ha1 (Nat.dvd_one.mp h.2.2))]
      exact S.zero_mem
  | prime_pow p k hp hk =>
    have hpm : p ∣ p ^ k := dvd_pow_self p hk.ne'
    exact heckeTDiag_prime_pow_mem hp (hT p hp hpm) (hs p hp hpm)
  | coprime d₁ d₂ _ _ hcop ih₁ ih₂ =>
    by_cases hcond : 0 < a ∧ 0 < d₁ * d₂ ∧ a ∣ d₁ * d₂
    swap
    · rw [heckeTDiag_eq_zero hcond]
      exact S.zero_mem
    set a₁ := a.gcd d₁
    set a₂ := a.gcd d₂
    have ha_eq : a₁ * a₂ = a := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hcond.2.2
    have hcop_det : Nat.Coprime (a₁ * d₁) (a₂ * d₂) := by
      have haa : Nat.Coprime a₁ a₂ :=
        hcop.of_dvd (Nat.gcd_dvd_right a d₁) (Nat.gcd_dvd_right a d₂)
      have hc1 : Nat.Coprime a₁ d₂ := hcop.of_dvd_left (Nat.gcd_dvd_right a d₁)
      have hc2 : Nat.Coprime d₁ a₂ := hcop.of_dvd_right (Nat.gcd_dvd_right a d₂)
      exact (haa.mul_right hc1).mul_left (hc2.mul_right hcop)
    rw [← ha_eq, ← heckeTDiag_mul_of_coprime a₁ a₂ d₁ d₂ hcop_det]
    exact S.mul_mem
      (ih₁ (fun p hp hpd ↦ hT p hp (hpd.mul_right d₂))
        (fun p hp hpd ↦ hs p hp (hpd.mul_right d₂)))
      (ih₂ (fun p hp hpd ↦ hT p hp (hpd.mul_left d₁))
        (fun p hp hpd ↦ hs p hp (hpd.mul_left d₁)))

/-- The integral `GL₂` Hecke ring `IntegralHeckeRing 2` is generated as a ring by the prime Hecke
operators `{T(p) | p prime}` and prime scalar operators `{T(p, p) | p prime}`. -/
theorem closure_heckeT_prime_heckeTScalar_prime_eq_top :
    Subring.closure
      ({f : IntegralHeckeRing 2 | ∃ p : ℕ, p.Prime ∧ f = heckeT p} ∪
        {f : IntegralHeckeRing 2 | ∃ p : ℕ, p.Prime ∧ f = heckeTScalar p}) = ⊤ := by
  set S := Subring.closure
    ({f : IntegralHeckeRing 2 | ∃ p : ℕ, p.Prime ∧ f = heckeT p} ∪
      {f : IntegralHeckeRing 2 | ∃ p : ℕ, p.Prime ∧ f = heckeTScalar p})
  rw [eq_top_iff]
  intro f _
  have hf_span : f ∈ Submodule.span ℤ (Set.range fun a : CanonicalDiagonal 2 ↦ diagElem a.1) := by
    rw [span_diagElem_eq_top]
    trivial
  refine Submodule.span_induction ?_ S.zero_mem (fun _ _ _ _ hx hy ↦ S.add_mem hx hy)
    (fun c _ _ hx ↦ S.zsmul_mem hx c) hf_span
  rintro _ ⟨⟨a, hpos, hchain⟩, rfl⟩
  change diagElem a ∈ S
  have ha_eq : a = ![a 0, a 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [ha_eq, ← heckeTDiag_eq_diagElem (hpos 1) (isDvdChain_iff.mp hchain (Fin.zero_le 1))]
  exact heckeTDiag_mem_of_forall_prime_dvd
    (fun p hp _ ↦ Subring.subset_closure (Or.inl ⟨p, hp, rfl⟩))
    (fun p hp _ ↦ Subring.subset_closure (Or.inr ⟨p, hp, rfl⟩))

/-! ### Shared power-series helpers for order-two linear recurrences -/

private lemma coeff_eulerDenomAux {R : Type*} [Ring R] (A B : R) (n : ℕ) :
    PowerSeries.coeff n (1 - PowerSeries.C A * PowerSeries.X +
      PowerSeries.C B * PowerSeries.X ^ 2) =
      if n = 0 then 1 else if n = 1 then -A else if n = 2 then B else 0 := by
  have h0 : PowerSeries.coeff n (1 : PowerSeries R) = if n = 0 then 1 else 0 :=
    PowerSeries.coeff_one n
  have hA : PowerSeries.coeff n (PowerSeries.C A * PowerSeries.X) =
      if n = 1 then A else 0 := by
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_C_mul_X_pow]
  have hB : PowerSeries.coeff n (PowerSeries.C B * PowerSeries.X ^ 2) =
      if n = 2 then B else 0 :=
    PowerSeries.coeff_C_mul_X_pow B 2 n
  rw [map_add, map_sub, h0, hA, hB]
  rcases n with _ | _ | _ | k <;> simp

private lemma eulerDenom_mul_mk_eq_one {R : Type*} [Ring R] (A B : R) (d : ℕ → R)
    (hd0 : d 0 = 1) (hd1 : d 1 = A) (hrec : ∀ k : ℕ, d (k + 2) = A * d (k + 1) - B * d k) :
    (1 - PowerSeries.C A * PowerSeries.X + PowerSeries.C B * PowerSeries.X ^ 2) *
      PowerSeries.mk d = 1 := by
  rw [sq, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, mul_assoc]
  ext n
  rcases n with _ | _ | k
  · simp [hd0]
  · simp [hd0, hd1]
  · have h1 : PowerSeries.coeff (k + 2) (1 : PowerSeries R) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right_iff.mpr (by omega)
    rw [map_add, map_sub, h1, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, hrec k]
    abel

private lemma powerSeries_mul_comm_of_mul_comm {R : Type*} [Semiring R]
    (hcomm : ∀ a b : R, a * b = b * a) (φ ψ : PowerSeries R) :
    φ * ψ = ψ * φ := by
  let : CommSemiring R := { ‹Semiring R› with mul_comm := hcomm }
  exact mul_comm φ ψ

/-! ### Rational prime-power generating series at level one -/

/-- Formal prime-power generating series `F_p(X) = ∑_{k ≥ 0} T(p ^ k) X ^ k` in
`PowerSeries (IntegralHeckeRing 2)`. -/
noncomputable def heckeTPrimePowerSeries (p : ℕ) : PowerSeries (IntegralHeckeRing 2) :=
  PowerSeries.mk fun k ↦ heckeT (p ^ k)

/-- Quadratic Hecke Euler denominator `D_p(X) = 1 - T(p) X + p T(p, p) X ^ 2` in
`PowerSeries (IntegralHeckeRing 2)`. -/
noncomputable def heckeTEulerDenom (p : ℕ) : PowerSeries (IntegralHeckeRing 2) :=
  1 - PowerSeries.C (heckeT p) * PowerSeries.X +
    PowerSeries.C ((p : ℤ) • heckeTScalar p) * PowerSeries.X ^ 2

/-- Defining equation for `heckeTPrimePowerSeries`. -/
lemma heckeTPrimePowerSeries_def (p : ℕ) :
    heckeTPrimePowerSeries p = PowerSeries.mk fun k ↦ heckeT (p ^ k) := by
  rfl

/-- Defining equation for `heckeTEulerDenom`. -/
lemma heckeTEulerDenom_def (p : ℕ) :
    heckeTEulerDenom p =
      1 - PowerSeries.C (heckeT p) * PowerSeries.X +
        PowerSeries.C ((p : ℤ) • heckeTScalar p) * PowerSeries.X ^ 2 := by
  rfl

/-- The `k`-th coefficient of `heckeTPrimePowerSeries p` is `heckeT (p ^ k)`. -/
@[simp, grind =]
lemma coeff_heckeTPrimePowerSeries (p k : ℕ) :
    PowerSeries.coeff k (heckeTPrimePowerSeries p) = heckeT (p ^ k) := by
  rw [heckeTPrimePowerSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `heckeTPrimePowerSeries p` is `1`. -/
@[simp, grind =]
lemma constantCoeff_heckeTPrimePowerSeries (p : ℕ) :
    PowerSeries.constantCoeff (heckeTPrimePowerSeries p) = 1 := by
  rw [heckeTPrimePowerSeries_def, PowerSeries.constantCoeff_mk, pow_zero, heckeT_one]

/-- The constant coefficient of `heckeTEulerDenom p` is `1`. -/
@[simp, grind =]
lemma constantCoeff_heckeTEulerDenom (p : ℕ) :
    PowerSeries.constantCoeff (heckeTEulerDenom p) = 1 := by
  rw [heckeTEulerDenom_def]
  simp [pow_two]

/-- The degree-`1` coefficient of `heckeTEulerDenom p` is `-heckeT p`. -/
@[simp]
lemma coeff_one_heckeTEulerDenom (p : ℕ) :
    PowerSeries.coeff 1 (heckeTEulerDenom p) = -heckeT p := by
  rw [heckeTEulerDenom_def, coeff_eulerDenomAux]
  simp

/-- The degree-`2` coefficient of `heckeTEulerDenom p` is `(p : ℤ) • heckeTScalar p`. -/
@[simp]
lemma coeff_two_heckeTEulerDenom (p : ℕ) :
    PowerSeries.coeff 2 (heckeTEulerDenom p) = (p : ℤ) • heckeTScalar p := by
  rw [heckeTEulerDenom_def, coeff_eulerDenomAux]
  simp

/-- All coefficients of `heckeTEulerDenom p` above degree `2` vanish. -/
lemma coeff_heckeTEulerDenom_of_two_lt (p : ℕ) {n : ℕ} (hn : 2 < n) :
    PowerSeries.coeff n (heckeTEulerDenom p) = 0 := by
  rw [heckeTEulerDenom_def, coeff_eulerDenomAux]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h0, h1, h2]

/-- Left-inverse rationality identity at level one: for prime `p`,
`heckeTEulerDenom p * heckeTPrimePowerSeries p = 1` in `PowerSeries (IntegralHeckeRing 2)`. -/
theorem heckeTEulerDenom_mul_heckeTPrimePowerSeries {p : ℕ} (hp : p.Prime) :
    heckeTEulerDenom p * heckeTPrimePowerSeries p = 1 := by
  rw [heckeTEulerDenom_def, heckeTPrimePowerSeries_def]
  refine eulerDenom_mul_mk_eq_one (heckeT p) ((p : ℤ) • heckeTScalar p)
    (fun k ↦ heckeT (p ^ k)) (by simp) (by simp) fun k ↦ ?_
  have hrec := heckeT_prime_pow_recurrence p hp (k + 1) (Nat.succ_pos k)
  rw [show k + 1 + 1 = k + 2 by omega, Nat.add_sub_cancel] at hrec
  rw [hrec, smul_mul_assoc]

/-- Right-inverse rationality identity at level one: for prime `p`,
`heckeTPrimePowerSeries p * heckeTEulerDenom p = 1` in `PowerSeries (IntegralHeckeRing 2)`. -/
theorem heckeTPrimePowerSeries_mul_heckeTEulerDenom {p : ℕ} (hp : p.Prime) :
    heckeTPrimePowerSeries p * heckeTEulerDenom p = 1 := by
  rw [powerSeries_mul_comm_of_mul_comm mul_comm_integralHeckeRing_two]
  exact heckeTEulerDenom_mul_heckeTPrimePowerSeries hp

/-- For prime `p`, `heckeTEulerDenom p` bundled as a unit in `(PowerSeries (IntegralHeckeRing 2))ˣ`
with two-sided inverse `heckeTPrimePowerSeries p`. -/
noncomputable def heckeTEulerDenomUnit {p : ℕ} (hp : p.Prime) :
    (PowerSeries (IntegralHeckeRing 2))ˣ where
  val := heckeTEulerDenom p
  inv := heckeTPrimePowerSeries p
  val_inv := heckeTEulerDenom_mul_heckeTPrimePowerSeries hp
  inv_val := heckeTPrimePowerSeries_mul_heckeTEulerDenom hp

/-- Underlying power series of `heckeTEulerDenomUnit`. -/
@[simp, grind =]
lemma val_heckeTEulerDenomUnit {p : ℕ} (hp : p.Prime) :
    ((heckeTEulerDenomUnit hp : (PowerSeries (IntegralHeckeRing 2))ˣ) :
      PowerSeries (IntegralHeckeRing 2)) = heckeTEulerDenom p := by
  rfl

/-- Underlying power series of the inverse of `heckeTEulerDenomUnit`. -/
@[simp, grind =]
lemma val_inv_heckeTEulerDenomUnit {p : ℕ} (hp : p.Prime) :
    (((heckeTEulerDenomUnit hp)⁻¹ : (PowerSeries (IntegralHeckeRing 2))ˣ) :
      PowerSeries (IntegralHeckeRing 2)) = heckeTPrimePowerSeries p := by
  rfl

/-- Pushing `heckeTEulerDenom_mul_heckeTPrimePowerSeries` forward along the degree homomorphism
`LeftCosetModule.deg` yields `((1 - X) * (1 - p X)) * ∑_{k ≥ 0} σ₁(p ^ k) X ^ k = 1` in `ℤ⟦X⟧`. -/
theorem euler_denom_mul_sigma_one_prime_pow_series {p : ℕ} (hp : p.Prime) :
    ((1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X)) *
      PowerSeries.mk (fun k ↦ (ArithmeticFunction.sigma 1 (p ^ k) : ℤ)) = 1 := by
  set φ := LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ
  have h := congrArg (PowerSeries.map φ) (heckeTEulerDenom_mul_heckeTPrimePowerSeries hp)
  rw [map_mul, map_one] at h
  have hF : PowerSeries.map φ (heckeTPrimePowerSeries p) =
      PowerSeries.mk (fun k ↦ (ArithmeticFunction.sigma 1 (p ^ k) : ℤ)) := by
    ext k
    simp [φ]
  have hdeg_p : φ (heckeT p) = 1 + (p : ℤ) := by
    have hp1 := deg_heckeT_prime_pow p hp 1
    simpa [φ, Finset.sum_range_succ] using hp1
  have hdeg_s : φ ((p : ℤ) • heckeTScalar p) = (p : ℤ) := by
    rw [map_zsmul, smul_eq_mul]
    simp [φ, deg_heckeTScalar_of_pos hp.pos]
  have hD : PowerSeries.map φ (heckeTEulerDenom p) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℤ) * PowerSeries.X) := by
    rw [heckeTEulerDenom_def, map_add, map_sub, map_one, map_mul, map_mul, map_pow,
      PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hdeg_p, hdeg_s]
    simp only [map_add, map_one]
    ring
  rwa [hD, hF] at h

/-! ### Rational prime-power generating series at level `Γ₀(N)` -/

section Gamma0Series

variable (N : ℕ) [NeZero N]

/-- Formal generating series `F_{N, p}(X) = ∑_{k ≥ 0} T_{N, p}^{(k)} X ^ k` of the `Γ₀(N)`
recurrence family in `PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)`. -/
noncomputable def heckeTGamma0PrimePowerSeries (p : ℕ) :
    PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) :=
  PowerSeries.mk (heckeTGeneratorRecGamma0 N p)

/-- Quadratic Euler denominator `D_{N, p}(X) = 1 - T_N^gen(p) X + p S_N(p) X ^ 2` in
`PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)`. -/
noncomputable def heckeTGamma0EulerDenom (p : ℕ) :
    PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) :=
  1 - PowerSeries.C (heckeTGeneratorGamma0 N p) * PowerSeries.X +
    PowerSeries.C ((p : ℤ) • heckeTScalarGamma0 N p) * PowerSeries.X ^ 2

/-- Defining equation for `heckeTGamma0PrimePowerSeries`. -/
lemma heckeTGamma0PrimePowerSeries_def (p : ℕ) :
    heckeTGamma0PrimePowerSeries N p = PowerSeries.mk (heckeTGeneratorRecGamma0 N p) := by
  rfl

/-- Defining equation for `heckeTGamma0EulerDenom`. -/
lemma heckeTGamma0EulerDenom_def (p : ℕ) :
    heckeTGamma0EulerDenom N p =
      1 - PowerSeries.C (heckeTGeneratorGamma0 N p) * PowerSeries.X +
        PowerSeries.C ((p : ℤ) • heckeTScalarGamma0 N p) * PowerSeries.X ^ 2 := by
  rfl

/-- The `k`-th coefficient of `heckeTGamma0PrimePowerSeries N p` is
`heckeTGeneratorRecGamma0 N p k`. -/
@[simp, grind =]
lemma coeff_heckeTGamma0PrimePowerSeries (p k : ℕ) :
    PowerSeries.coeff k (heckeTGamma0PrimePowerSeries N p) = heckeTGeneratorRecGamma0 N p k := by
  rw [heckeTGamma0PrimePowerSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `heckeTGamma0PrimePowerSeries N p` is `1`. -/
@[simp, grind =]
lemma constantCoeff_heckeTGamma0PrimePowerSeries (p : ℕ) :
    PowerSeries.constantCoeff (heckeTGamma0PrimePowerSeries N p) = 1 := by
  rw [heckeTGamma0PrimePowerSeries_def, PowerSeries.constantCoeff_mk,
    heckeTGeneratorRecGamma0_zero]

/-- The constant coefficient of `heckeTGamma0EulerDenom N p` is `1`. -/
@[simp, grind =]
lemma constantCoeff_heckeTGamma0EulerDenom (p : ℕ) :
    PowerSeries.constantCoeff (heckeTGamma0EulerDenom N p) = 1 := by
  rw [heckeTGamma0EulerDenom_def]
  simp [pow_two]

/-- The degree-`1` coefficient of `heckeTGamma0EulerDenom N p` is
`-heckeTGeneratorGamma0 N p`. -/
@[simp]
lemma coeff_one_heckeTGamma0EulerDenom (p : ℕ) :
    PowerSeries.coeff 1 (heckeTGamma0EulerDenom N p) = -heckeTGeneratorGamma0 N p := by
  rw [heckeTGamma0EulerDenom_def, coeff_eulerDenomAux]
  simp

/-- The degree-`2` coefficient of `heckeTGamma0EulerDenom N p` is
`(p : ℤ) • heckeTScalarGamma0 N p`. -/
@[simp]
lemma coeff_two_heckeTGamma0EulerDenom (p : ℕ) :
    PowerSeries.coeff 2 (heckeTGamma0EulerDenom N p) = (p : ℤ) • heckeTScalarGamma0 N p := by
  rw [heckeTGamma0EulerDenom_def, coeff_eulerDenomAux]
  simp

/-- All coefficients of `heckeTGamma0EulerDenom N p` above degree `2` vanish. -/
lemma coeff_heckeTGamma0EulerDenom_of_two_lt (p : ℕ) {n : ℕ} (hn : 2 < n) :
    PowerSeries.coeff n (heckeTGamma0EulerDenom N p) = 0 := by
  rw [heckeTGamma0EulerDenom_def, coeff_eulerDenomAux]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h0, h1, h2]

/-- Unconditional left-inverse rationality identity at level `Γ₀(N)`: for every `p : ℕ`,
`heckeTGamma0EulerDenom N p * heckeTGamma0PrimePowerSeries N p = 1`. -/
theorem heckeTGamma0EulerDenom_mul_heckeTGamma0PrimePowerSeries (p : ℕ) :
    heckeTGamma0EulerDenom N p * heckeTGamma0PrimePowerSeries N p = 1 := by
  rw [heckeTGamma0EulerDenom_def, heckeTGamma0PrimePowerSeries_def]
  exact eulerDenom_mul_mk_eq_one (heckeTGeneratorGamma0 N p)
    ((p : ℤ) • heckeTScalarGamma0 N p) (heckeTGeneratorRecGamma0 N p)
    (heckeTGeneratorRecGamma0_zero N p) (heckeTGeneratorRecGamma0_one N p)
    (heckeTGeneratorRecGamma0_succ_succ N p)

/-- Unconditional right-inverse rationality identity at level `Γ₀(N)`: for every `p : ℕ`,
`heckeTGamma0PrimePowerSeries N p * heckeTGamma0EulerDenom N p = 1`. -/
theorem heckeTGamma0PrimePowerSeries_mul_heckeTGamma0EulerDenom (p : ℕ) :
    heckeTGamma0PrimePowerSeries N p * heckeTGamma0EulerDenom N p = 1 := by
  rw [powerSeries_mul_comm_of_mul_comm
      (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution N)
        (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N))]
  exact heckeTGamma0EulerDenom_mul_heckeTGamma0PrimePowerSeries N p

/-- For every `p : ℕ`, `heckeTGamma0EulerDenom N p` bundled as a unit in
`(PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ))ˣ` with inverse
`heckeTGamma0PrimePowerSeries N p`. -/
noncomputable def heckeTGamma0EulerDenomUnit (p : ℕ) :
    (PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ))ˣ where
  val := heckeTGamma0EulerDenom N p
  inv := heckeTGamma0PrimePowerSeries N p
  val_inv := heckeTGamma0EulerDenom_mul_heckeTGamma0PrimePowerSeries N p
  inv_val := heckeTGamma0PrimePowerSeries_mul_heckeTGamma0EulerDenom N p

/-- Underlying power series of `heckeTGamma0EulerDenomUnit`. -/
@[simp, grind =]
lemma val_heckeTGamma0EulerDenomUnit (p : ℕ) :
    ((heckeTGamma0EulerDenomUnit N p :
      (PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ))ˣ) :
      PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)) =
      heckeTGamma0EulerDenom N p := by
  rfl

/-- Underlying power series of the inverse of `heckeTGamma0EulerDenomUnit`. -/
@[simp, grind =]
lemma val_inv_heckeTGamma0EulerDenomUnit (p : ℕ) :
    (((heckeTGamma0EulerDenomUnit N p)⁻¹ :
      (PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ))ˣ) :
      PowerSeries (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ)) =
      heckeTGamma0PrimePowerSeries N p := by
  rfl

-- Deliberately not `@[simp]`: `coeff_heckeTGamma0PrimePowerSeries` already simplifies the LHS.
/-- When `p` is prime, the `k`-th coefficient of `heckeTGamma0PrimePowerSeries N p` agrees with the
composite level-`Γ₀(N)` Hecke operator `heckeTCompositeGamma0 N (p ^ k)`. -/
theorem coeff_heckeTGamma0PrimePowerSeries_of_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    PowerSeries.coeff k (heckeTGamma0PrimePowerSeries N p) =
      heckeTCompositeGamma0 N (p ^ k) := by
  rw [coeff_heckeTGamma0PrimePowerSeries, heckeTCompositeGamma0_prime_pow N hp k]

/-- When `p` is not coprime to the level `N`, the quadratic scalar term vanishes and
`heckeTGamma0EulerDenom N p` degenerates to the linear polynomial `1 - T_N^gen(p) X`. -/
@[simp]
theorem heckeTGamma0EulerDenom_of_not_coprime {p : ℕ} (hpN : ¬Nat.Coprime p N) :
    heckeTGamma0EulerDenom N p =
      1 - PowerSeries.C (heckeTGeneratorGamma0 N p) * PowerSeries.X := by
  rw [heckeTGamma0EulerDenom_def, heckeTScalarGamma0_of_not_coprime N hpN, smul_zero, map_zero,
    zero_mul, add_zero]

-- Deliberately not `@[simp]`: `coeff_heckeTGamma0PrimePowerSeries` already simplifies the LHS.
/-- When `p` is not coprime to the level `N`, the `k`-th coefficient of
`heckeTGamma0PrimePowerSeries N p` equals `heckeTGeneratorGamma0 N p ^ k`. -/
theorem coeff_heckeTGamma0PrimePowerSeries_of_not_coprime {p : ℕ} (hpN : ¬Nat.Coprime p N)
    (k : ℕ) :
    PowerSeries.coeff k (heckeTGamma0PrimePowerSeries N p) =
      heckeTGeneratorGamma0 N p ^ k := by
  rw [coeff_heckeTGamma0PrimePowerSeries,
    heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime N hpN k]

end Gamma0Series

/-! ### Concrete nontriviality and good-vs-bad prime separation examples -/

section Examples

/-- The integral `GL₂` Hecke ring at level one is nontrivial (scoped to `PaperLib.HeckeRing.GL2`
to avoid overlapping rank-general `Nontrivial` instances on `IntegralHeckeRing`). -/
scoped instance instNontrivialIntegralHeckeRingTwo : Nontrivial (IntegralHeckeRing 2) :=
  (LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ).domain_nontrivial

/-- For every nonzero level `N`, the integral `Γ₀(N)` Hecke ring is nontrivial. -/
scoped instance instNontrivialHeckeRingGamma0 (N : ℕ) [NeZero N] :
    Nontrivial (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ) :=
  (LeftCosetModule.deg (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ).domain_nontrivial

/-- Concrete nontriviality example at `p = 2`: the level-one Hecke operator `T(2)` is nonzero in
`IntegralHeckeRing 2`. -/
theorem heckeT_two_ne_zero : heckeT 2 ≠ 0 := by
  intro h
  have hdeg := congrArg (LeftCosetModule.deg (posDetInt 2) (SLnZ 2) ℤ) h
  rw [deg_heckeT, map_zero] at hdeg
  have h2 : ArithmeticFunction.sigma 1 2 ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 2 (by decide)).ne'
  exact h2 (Int.natCast_eq_zero.mp hdeg)

/-- Concrete bad-prime separation example (`p = 2`, `N = 2`): `S₂(2) = 0` and the degree-`2`
coefficient of `heckeTGamma0EulerDenom 2 2` vanishes. -/
theorem heckeTScalarGamma0_two_two_eq_zero :
    heckeTScalarGamma0 2 2 = 0 ∧
      PowerSeries.coeff 2 (heckeTGamma0EulerDenom 2 2) = 0 := by
  have hnc : ¬Nat.Coprime 2 2 := by decide
  exact ⟨heckeTScalarGamma0_of_not_coprime 2 hnc, by simp⟩

/-- Concrete good-prime separation example (`p = 2`, `N = 3`): `S₃(2) ≠ 0` and the degree-`2`
coefficient of `heckeTGamma0EulerDenom 3 2` is nonzero. -/
theorem heckeTScalarGamma0_three_two_ne_zero :
    heckeTScalarGamma0 3 2 ≠ 0 ∧
      PowerSeries.coeff 2 (heckeTGamma0EulerDenom 3 2) ≠ 0 := by
  classical
  have hcop : Nat.Coprime 2 3 := by decide
  have hs := heckeTScalarGamma0_of_coprime 3 (by decide : 0 < 2) hcop
  set D := diagCosetGamma0 3 ![2, 2] fun _ ↦ hcop
  refine ⟨fun h0 ↦ ?_, fun h2 ↦ ?_⟩
  · have hD := congrArg (fun f ↦ f D) (hs.symm.trans h0)
    simp at hD
  · rw [coeff_two_heckeTGamma0EulerDenom, hs] at h2
    have h2' : HeckeCosetModule.single ℤ D 1 + HeckeCosetModule.single ℤ D 1 = 0 := by
      simpa [two_smul] using h2
    have hD := congrArg (fun f ↦ f D) h2'
    simp at hD

end Examples

end PaperLib.HeckeRing.GL2
