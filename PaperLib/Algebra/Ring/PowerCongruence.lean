/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Algebra.Ring.Action.End
import TauCeti.Algebra.Ring.Action.PrimeOrder
import TauCeti.Algebra.Ring.GeomSum

/-!
# Noncommutative Taylor Remainders, Lucas Powers, $p^k$-Congruences, and Ring Actions

This module extends `TauCeti.Algebra.Ring.GeomSum`, `TauCeti.Algebra.Ring.FrobeniusLift`,
`TauCeti.Algebra.Ring.Action.End`, and `TauCeti.Algebra.Ring.Action.PrimeOrder` across associative
power identities, $p^k$-congruence lifting, and finite group actions on semirings and rings,
proved unconditionally under standard Lean axioms:

1. **Sylvester intertwiners, constructive Taylor remainders, Lucas power reduction, and nilpotent
   binomial truncation**: noncommutative Sylvester intertwining, Pascal-triangle Taylor remainders
   `PaperLib.Ring.oneAddPowRem`, two-parameter Lucas sequences `PaperLib.Ring.quadraticLucas`,
   arbitrary-index nilpotent binomial truncation, and invertible-exponent unipotent torsion
   rigidity.
2. **Teichmüller–Witt lifting, Dieudonné–Cartier–Dwork Frobenius-lift congruences, and Legendre
   factorial divisibility**: prime-power congruence lifting in arbitrary rings, Frobenius-lift
   congruences modulo `p ^ (k + 1)` with `ℤ[X]` sharpness witnesses
   (`PaperLib.Ring.frobShiftTwoPolyHom`), and Legendre divisibility of
   `s ^ (n.factorial.factorization p)` and `s ^ n` by `n.factorial`.
3. **Faithful quotient actions, invariant subring lattices, and finite norm-trace maps**:
   faithfulness via `MonoidHom.ker (MulSemiringAction.toRingAut G S)`, faithful quotient actions,
   generating-set orbit faithfulness, Galois descent `(R^N)^{G/N} = R^G`, bundled finite trace and
   norm (`PaperLib.MulSemiringAction.algTrace`, `PaperLib.MulSemiringAction.algNorm`), Serre's
   prime-order invariant-ideal expansion, and coordinate permutation actions on `ι → R`.

## Main definitions

* `PaperLib.Ring.oneAddPowRem`: constructive `k`-th order binomial Taylor remainder of `(1 + x) ^ r`
  in an associative unital semiring.
* `PaperLib.Ring.quadraticLucas`: two-parameter Lucas sequence `U_n(c, d)` in an associative unital
  semiring.
* `PaperLib.Ring.frobShiftTwoPolyHom`: polynomial Frobenius-lift endomorphism `ℤ[X] →+* ℤ[X]`
  sending `X ↦ X ^ 2 + 2`.
* `PaperLib.MulSemiringAction.algTrace`, `PaperLib.MulSemiringAction.algNorm`: bundled
  `R^G`-linear trace and multiplicative norm homomorphisms into `FixedPoints.subsemiring R G`.

## Main results

* `PaperLib.Ring.mul_geom_sum₂_sub_geom_sum₂_mul`,
  `PaperLib.Ring.mul_geom_sum₂_eq_geom_sum₂_mul_of_pow_eq`,
  `PaperLib.Ring.commute_oneAddPowRem`,
  `PaperLib.Ring.one_add_pow_eq_sum_add_pow_mul_oneAddPowRem`: Sylvester intertwining and exact
  constructive Taylor expansion.
* `PaperLib.Ring.pow_succ_eq_quadraticLucas_mul_add`,
  `PaperLib.Ring.pow_succ_eq_mul_quadraticLucas_add`, `PaperLib.Ring.quadraticLucas_add_one`:
  noncommutative quadratic power reduction and two-index Lucas addition law.
* `PaperLib.Commute.add_pow_eq_sum_range_of_pow_eq_zero`,
  `PaperLib.Ring.one_add_pow_eq_sum_range_of_pow_eq_zero`,
  `PaperLib.Ring.eq_zero_of_isNilpotent_of_one_add_pow_eq_one`: arbitrary-index nilpotent binomial
  truncation and unipotent torsion rigidity.
* `PaperLib.Ring.exists_pow_prime_pow_sub_pow_prime_pow_eq`,
  `PaperLib.Ring.pow_prime_add_dvd_pow_prime_pow_sub`,
  `PaperLib.Ring.pow_prime_dvd_apply_pow_prime_pow_sub`,
  `PaperLib.Ring.pow_prime_dvd_pow_apply_pow_prime_pow_sub`,
  `PaperLib.Ring.dvd_frobShiftTwoPolyHom_sub_sq`,
  `PaperLib.Ring.not_four_dvd_frobShiftTwoPolyHom_sq_X`,
  `PaperLib.Ring.not_four_dvd_frobShiftTwoPolyHom_sq_two`,
  `PaperLib.Ring.natCast_factorial_dvd_pow_factorization`,
  `PaperLib.Ring.natCast_factorial_dvd_pow`: Teichmüller–Witt lifting, Dieudonné–Cartier–Dwork
  congruences, sharpness witnesses, and Legendre factorial divisibility.
* `PaperLib.MulSemiringAction.faithfulSMul_iff_ker_toRingAut_eq_bot`,
  `PaperLib.MulSemiringAction.smul_restrict_injective_of_adjoin_eq_top`,
  `PaperLib.FixedPoints.subsemiring_antitone`, `PaperLib.FixedPoints.subring_antitone`,
  `PaperLib.FixedPoints.mem_subring_quotient_iff`,
  `PaperLib.FixedPoints.map_subtype_subring_quotient`,
  `PaperLib.MulSemiringAction.exists_coe_algNorm_one_add_eq_of_prime_card`: faithful quotient
  actions, Galois fixed-subring descent, and Serre's prime-order invariant-ideal expansion.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  V, §3, Lemme 5, MR354618.
* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978] (1978), Pure and Applied
  Mathematics 78, Ch. I, §§1–2; Ch. III, §17, ISBN 0-12-335150-2, MR506881.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Elements of Mathematics, Ch. I,
  §8; Ch. III, §2, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. VI, §§1–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Taylor remainder, Lucas sequence, nilpotent, Teichmüller lifting, Frobenius lift, Legendre
factorial, group action on rings, fixed subring, norm, trace
-/

public section

open Finset Polynomial

namespace PaperLib

namespace Ring

/-! ### 1. Sylvester geometric intertwiners and constructive Taylor remainders -/

section Sylvester

variable {S : Type*} [Ring S]

/-- Noncommutative Sylvester intertwining identity: for all `x, y : S` in a unital associative ring
and `m : ℕ`, `x * G_m(x, y) - G_m(x, y) * y = x ^ m - y ^ m` where
`G_m(x, y) = ∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)`. -/
theorem mul_geom_sum₂_sub_geom_sum₂_mul (x y : S) (m : ℕ) :
    x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) -
      (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y = x ^ m - y ^ m := by
  rw [sub_eq_sub_iff_add_eq_add, add_comm (x ^ m), TauCeti.mul_geom_sum₂_add_pow]

/-- When `x ^ m = y ^ m` in a ring, `∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)` intertwines `x` and
`y`. -/
theorem mul_geom_sum₂_eq_geom_sum₂_mul_of_pow_eq {x y : S} {m : ℕ} (h : x ^ m = y ^ m) :
    x * (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) =
      (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * y := by
  refine sub_eq_zero.mp ?_
  rw [mul_geom_sum₂_sub_geom_sum₂_mul, h, sub_self]

end Sylvester

section TaylorRemainder

variable {A : Type*} [Semiring A]

/-- The constructive `k`-th order binomial Taylor remainder `R_k(r, x)` of `(1 + x) ^ r` in an
associative unital semiring `A`, defined recursively by `R_0(r, x) = (1 + x) ^ r`,
`R_{k + 1}(0, x) = 0`, and `R_{k + 1}(r + 1, x) = R_{k + 1}(r, x) + R_k(r, x)`. -/
@[expose] def oneAddPowRem : ℕ → ℕ → A → A
  | 0, r, x => (1 + x) ^ r
  | _ + 1, 0, _ => 0
  | k + 1, r + 1, x => oneAddPowRem (k + 1) r x + oneAddPowRem k r x

/-- Zeroth-order Taylor remainder: `PaperLib.Ring.oneAddPowRem 0 r x = (1 + x) ^ r`. -/
@[simp, grind =]
theorem oneAddPowRem_zero (r : ℕ) (x : A) : oneAddPowRem 0 r x = (1 + x) ^ r := by rw [oneAddPowRem]

/-- Higher-order Taylor remainder at exponent `0` vanishes:
`PaperLib.Ring.oneAddPowRem (k + 1) 0 x = 0`. -/
@[simp, grind =]
theorem oneAddPowRem_succ_zero (k : ℕ) (x : A) : oneAddPowRem (k + 1) 0 x = 0 := by
  rw [oneAddPowRem]

/-- Pascal recursion for `PaperLib.Ring.oneAddPowRem`:
`oneAddPowRem (k + 1) (r + 1) x = oneAddPowRem (k + 1) r x + oneAddPowRem k r x`. -/
@[simp, grind =]
theorem oneAddPowRem_succ_succ (k r : ℕ) (x : A) :
    oneAddPowRem (k + 1) (r + 1) x = oneAddPowRem (k + 1) r x + oneAddPowRem k r x := by
  rw [oneAddPowRem]

/-- Every semiring homomorphism preserves `PaperLib.Ring.oneAddPowRem`. -/
theorem map_oneAddPowRem {B : Type*} [Semiring B] (f : A →+* B) (k r : ℕ) (x : A) :
    f (oneAddPowRem k r x) = oneAddPowRem k r (f x) := by
  induction k generalizing r with
  | zero => simp
  | succ k ihk => induction r with | zero => simp | succ r ihr => simp [ihr, ihk r]

/-- In any semiring `A`, `x` commutes with its Taylor remainder `oneAddPowRem k r x`. -/
theorem commute_oneAddPowRem (k r : ℕ) (x : A) : Commute x (oneAddPowRem k r x) := by
  induction k generalizing r with
  | zero =>
    rw [oneAddPowRem_zero]
    exact ((Commute.one_right x).add_right (Commute.refl x)).pow_right r
  | succ k ihk =>
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [oneAddPowRem_succ_succ]
      exact ihr.add_right (ihk r)

/-- Exact constructive `k`-th order binomial Taylor expansion in any semiring `A`:
`(1 + x) ^ r = ∑ j ∈ range k, (r.choose j : A) * x ^ j + x ^ k * oneAddPowRem k r x`. -/
theorem one_add_pow_eq_sum_add_pow_mul_oneAddPowRem (k r : ℕ) (x : A) :
    (1 + x) ^ r =
      ∑ j ∈ range k, (r.choose j : A) * x ^ j + x ^ k * oneAddPowRem k r x := by
  induction k generalizing r with
  | zero => simp
  | succ k ihk =>
    induction r with
    | zero =>
      -- Step 1: base case `r = 0`, where only the `j = 0` binomial term survives.
      rw [pow_zero, sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        oneAddPowRem_succ_zero, mul_zero, add_zero]
      have hsum : ∑ i ∈ range k, (Nat.choose 0 (i + 1) : A) * x ^ (i + 1) = 0 :=
        sum_eq_zero fun i _ ↦ by simp
      rw [hsum, zero_add]
    | succ r ihr =>
      -- Step 2: inductive step via `(1 + x) ^ (r + 1) = (1 + x) ^ r + x * (1 + x) ^ r`.
      have hmul : (1 + x) ^ (r + 1) = (1 + x) ^ r + x * (1 + x) ^ r := by
        have hcomm : Commute (1 + x) x := (Commute.one_left x).add_left (Commute.refl x)
        rw [pow_succ, mul_add, mul_one, (hcomm.pow_left r).eq]
      rw [hmul]
      conv_lhs => arg 1; rw [ihr]
      conv_lhs => arg 2; rw [ihk r]
      rw [mul_add, mul_sum, ← mul_assoc, ← pow_succ']
      have hxsum : ∑ i ∈ range k, x * ((r.choose i : A) * x ^ i) =
          ∑ i ∈ range k, (r.choose i : A) * x ^ (i + 1) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, (Nat.cast_commute (r.choose i) x).symm.eq, mul_assoc, ← pow_succ']
      rw [hxsum]
      conv_lhs => arg 1; arg 1; rw [sum_range_succ']
      conv_rhs => arg 1; rw [sum_range_succ']
      rw [Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      have hpascal : ∑ i ∈ range k, (r.choose (i + 1) : A) * x ^ (i + 1) +
          ∑ i ∈ range k, (r.choose i : A) * x ^ (i + 1) =
          ∑ i ∈ range k, ((r + 1).choose (i + 1) : A) * x ^ (i + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← add_mul, ← Nat.cast_add, add_comm (r.choose (i + 1)), ← Nat.choose_succ_succ]
      rw [oneAddPowRem_succ_succ, mul_add]
      calc
        (∑ i ∈ range k, (r.choose (i + 1) : A) * x ^ (i + 1) + 1 +
            x ^ (k + 1) * oneAddPowRem (k + 1) r x) +
          (∑ i ∈ range k, (r.choose i : A) * x ^ (i + 1) +
            x ^ (k + 1) * oneAddPowRem k r x)
          = (∑ i ∈ range k, (r.choose (i + 1) : A) * x ^ (i + 1) +
              ∑ i ∈ range k, (r.choose i : A) * x ^ (i + 1)) + 1 +
            (x ^ (k + 1) * oneAddPowRem (k + 1) r x + x ^ (k + 1) * oneAddPowRem k r x) := by
              simp only [add_assoc, add_left_comm, add_comm]
        _ = (∑ i ∈ range k, ((r + 1).choose (i + 1) : A) * x ^ (i + 1) + 1) +
            (x ^ (k + 1) * oneAddPowRem (k + 1) r x + x ^ (k + 1) * oneAddPowRem k r x) := by
              rw [hpascal, add_assoc]

end TaylorRemainder

/-! ### 2. Two-parameter Lucas sequences and quadratic power reduction -/

section QuadraticLucas

variable {R : Type*} [Semiring R]

/-- The two-parameter Lucas sequence `U_n(c, d)` in an associative unital semiring `R`, defined by
`U_0(c, d) = 0`, `U_1(c, d) = 1`, and `U_{n + 2}(c, d) = c * U_{n + 1}(c, d) + d * U_n(c, d)`. -/
@[expose] def quadraticLucas (c d : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => c * quadraticLucas c d (n + 1) + d * quadraticLucas c d n

/-- Base value of `PaperLib.Ring.quadraticLucas` at index `0`. -/
@[simp, grind =]
theorem quadraticLucas_zero (c d : R) : quadraticLucas c d 0 = 0 := rfl

/-- Base value of `PaperLib.Ring.quadraticLucas` at index `1`. -/
@[simp, grind =]
theorem quadraticLucas_one (c d : R) : quadraticLucas c d 1 = 1 := rfl

/-- Two-step linear recurrence for `PaperLib.Ring.quadraticLucas`. -/
@[simp, grind =]
theorem quadraticLucas_add_two (c d : R) (n : ℕ) :
    quadraticLucas c d (n + 2) = c * quadraticLucas c d (n + 1) + d * quadraticLucas c d n := rfl

/-- At index `2`, `quadraticLucas c d 2 = c`. -/
theorem quadraticLucas_two (c d : R) : quadraticLucas c d 2 = c := by simp

/-- Every semiring homomorphism preserves `PaperLib.Ring.quadraticLucas`. -/
theorem map_quadraticLucas {S : Type*} [Semiring S] (f : R →+* S) (c d : R) (n : ℕ) :
    f (quadraticLucas c d n) = quadraticLucas (f c) (f d) n := by
  induction n using Nat.strongRecOn with | ind n ih => match n with
    | 0 | 1 => simp
    | m + 2 =>
      rw [quadraticLucas_add_two, quadraticLucas_add_two, map_add, map_mul, map_mul,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Any element `x : R` commuting with `c` and `d` commutes with `quadraticLucas c d n`. -/
theorem commute_quadraticLucas_of_commute {c d x : R} (hcx : Commute c x) (hdx : Commute d x)
    (n : ℕ) : Commute (quadraticLucas c d n) x := by
  induction n using Nat.strongRecOn with | ind n ih => match n with
    | 0 | 1 => simp
    | m + 2 =>
      exact (hcx.mul_left (ih (m + 1) (by omega))).add_left (hdx.mul_left (ih m (by omega)))

/-- When `Commute c d`, `c` commutes with every `quadraticLucas c d n`. -/
theorem commute_left_quadraticLucas {c d : R} (hcd : Commute c d) (n : ℕ) :
    Commute c (quadraticLucas c d n) :=
  (commute_quadraticLucas_of_commute (Commute.refl c) hcd.symm n).symm

/-- When `Commute c d`, `d` commutes with every `quadraticLucas c d n`. -/
theorem commute_right_quadraticLucas {c d : R} (hcd : Commute c d) (n : ℕ) :
    Commute d (quadraticLucas c d n) :=
  (commute_quadraticLucas_of_commute hcd (Commute.refl d) n).symm

/-- When `Commute c d`, any two Lucas terms `quadraticLucas c d m` and `quadraticLucas c d n`
commute. -/
theorem commute_quadraticLucas {c d : R} (hcd : Commute c d) (m n : ℕ) :
    Commute (quadraticLucas c d m) (quadraticLucas c d n) :=
  commute_quadraticLucas_of_commute (commute_left_quadraticLucas hcd n)
    (commute_right_quadraticLucas hcd n) m

/-- Right-multiplied quadratic power reduction in a semiring: if `a * a = c * a + d` and
`Commute c d` (without requiring `a` to commute with `c` or `d`), then
`a ^ (n + 1) = quadraticLucas c d (n + 1) * a + d * quadraticLucas c d n` for all `n : ℕ`. -/
theorem pow_succ_eq_quadraticLucas_mul_add {a c d : R} (ha : a * a = c * a + d)
    (hcd : Commute c d) (n : ℕ) :
    a ^ (n + 1) = quadraticLucas c d (n + 1) * a + d * quadraticLucas c d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hUn_c : quadraticLucas c d (n + 1) * c = c * quadraticLucas c d (n + 1) :=
      (commute_left_quadraticLucas hcd (n + 1)).symm.eq
    have hUn_d : quadraticLucas c d (n + 1) * d = d * quadraticLucas c d (n + 1) :=
      (commute_right_quadraticLucas hcd (n + 1)).symm.eq
    calc
      a ^ (n + 2) = a ^ (n + 1) * a := pow_succ a (n + 1)
      _ = (quadraticLucas c d (n + 1) * a + d * quadraticLucas c d n) * a := by rw [ih]
      _ = quadraticLucas c d (n + 1) * (a * a) + d * quadraticLucas c d n * a := by
            rw [add_mul, mul_assoc]
      _ = quadraticLucas c d (n + 1) * (c * a + d) + d * quadraticLucas c d n * a := by rw [ha]
      _ = (c * quadraticLucas c d (n + 1)) * a + d * quadraticLucas c d (n + 1) +
            d * quadraticLucas c d n * a := by
            rw [mul_add, ← mul_assoc (quadraticLucas c d (n + 1)) c a, hUn_c, hUn_d]
      _ = (c * quadraticLucas c d (n + 1) + d * quadraticLucas c d n) * a +
            d * quadraticLucas c d (n + 1) := by
            rw [add_mul]; ac_rfl
      _ = quadraticLucas c d (n + 2) * a + d * quadraticLucas c d (n + 1) := by
            rw [quadraticLucas_add_two]

/-- Left-multiplied quadratic power reduction in a semiring: when `a * a = c * a + d` and `c`, `d`,
`a` pairwise commute, `a ^ (n + 1) = a * quadraticLucas c d (n + 1) + quadraticLucas c d n * d`. -/
theorem pow_succ_eq_mul_quadraticLucas_add {a c d : R} (ha : a * a = c * a + d)
    (hca : Commute c a) (hda : Commute d a) (hcd : Commute c d) (n : ℕ) :
    a ^ (n + 1) = a * quadraticLucas c d (n + 1) + quadraticLucas c d n * d := by
  rw [pow_succ_eq_quadraticLucas_mul_add ha hcd n,
    (commute_quadraticLucas_of_commute hca hda (n + 1)).eq,
    (commute_right_quadraticLucas hcd n).eq]

/-- Two-index addition law for `PaperLib.Ring.quadraticLucas`: whenever `Commute c d` in a
semiring `R`,
`U_{m + n + 1}(c, d) = U_{m + 1}(c, d) * U_{n + 1}(c, d) + d * U_m(c, d) * U_n(c, d)`. -/
theorem quadraticLucas_add_one {c d : R} (hcd : Commute c d) (m n : ℕ) :
    quadraticLucas c d (m + n + 1) =
      quadraticLucas c d (m + 1) * quadraticLucas c d (n + 1) +
        d * quadraticLucas c d m * quadraticLucas c d n := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hm1_c : c * quadraticLucas c d (m + 1) = quadraticLucas c d (m + 1) * c :=
      (commute_left_quadraticLucas hcd (m + 1)).eq
    have hm1_d : d * quadraticLucas c d (m + 1) = quadraticLucas c d (m + 1) * d :=
      (commute_right_quadraticLucas hcd (m + 1)).eq
    calc
      quadraticLucas c d (m + (n + 1) + 1)
        = quadraticLucas c d ((m + 1) + n + 1) := by congr 1; omega
      _ = quadraticLucas c d (m + 2) * quadraticLucas c d (n + 1) +
            d * quadraticLucas c d (m + 1) * quadraticLucas c d n := ih (m + 1)
      _ = (c * quadraticLucas c d (m + 1) + d * quadraticLucas c d m) *
            quadraticLucas c d (n + 1) +
            d * quadraticLucas c d (m + 1) * quadraticLucas c d n := by
            rw [quadraticLucas_add_two]
      _ = quadraticLucas c d (m + 1) * (c * quadraticLucas c d (n + 1)) +
            d * quadraticLucas c d m * quadraticLucas c d (n + 1) +
            quadraticLucas c d (m + 1) * (d * quadraticLucas c d n) := by
            rw [add_mul, hm1_c, hm1_d]
            simp only [mul_assoc]
      _ = quadraticLucas c d (m + 1) * (c * quadraticLucas c d (n + 1) + d * quadraticLucas c d n) +
            d * quadraticLucas c d m * quadraticLucas c d (n + 1) := by
            rw [mul_add]; ac_rfl
      _ = quadraticLucas c d (m + 1) * quadraticLucas c d (n + 2) +
            d * quadraticLucas c d m * quadraticLucas c d (n + 1) := by
            rw [quadraticLucas_add_two]

end QuadraticLucas

end Ring

/-! ### 3. Arbitrary-index nilpotent binomial truncation and unipotent torsion rigidity -/

section NilpotentBinomial

namespace Commute

/-- Arbitrary-index nilpotent binomial truncation in a semiring: if `Commute x y` and `x ^ k = 0`,
then `(x + y) ^ n = ∑ j ∈ range k, n.choose j • (x ^ j * y ^ (n - j))` for every `n : ℕ`. -/
theorem add_pow_eq_sum_range_of_pow_eq_zero {A : Type*} [Semiring A] {x y : A}
    (hxy : _root_.Commute x y) {k : ℕ} (hx : x ^ k = 0) (n : ℕ) :
    (x + y) ^ n = ∑ j ∈ range k, n.choose j • (x ^ j * y ^ (n - j)) := by
  rw [hxy.add_pow]
  have hcast : ∀ j : ℕ, x ^ j * y ^ (n - j) * (n.choose j : A) =
      n.choose j • (x ^ j * y ^ (n - j)) := fun j ↦ by
    rw [nsmul_eq_mul, (Nat.cast_commute (n.choose j) (x ^ j * y ^ (n - j))).eq]
  simp_rw [hcast]
  rcases le_or_gt k (n + 1) with hkn | hnk
  · rw [← sum_range_add_sum_Ico _ hkn]
    have htail : ∑ j ∈ Ico k (n + 1), n.choose j • (x ^ j * y ^ (n - j)) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      rw [pow_eq_zero_of_le (mem_Ico.mp hj).1 hx, zero_mul, smul_zero]
    rw [htail, add_zero]
  · symm
    rw [← sum_range_add_sum_Ico _ hnk.le]
    have htail : ∑ j ∈ Ico (n + 1) k, n.choose j • (x ^ j * y ^ (n - j)) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (mem_Ico.mp hj).1), zero_smul]
    rw [htail, add_zero]

end Commute

namespace Ring

/-- Specialization of nilpotent binomial truncation to `(1 + x) ^ n` when `x ^ k = 0`. -/
theorem one_add_pow_eq_sum_range_of_pow_eq_zero {A : Type*} [Semiring A] {x : A} {k : ℕ}
    (hx : x ^ k = 0) (n : ℕ) :
    (1 + x) ^ n = ∑ j ∈ range k, n.choose j • x ^ j := by
  rw [add_comm, Commute.add_pow_eq_sum_range_of_pow_eq_zero (_root_.Commute.one_right x) hx n]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one]

/-- Unipotent torsion rigidity in a unital associative ring `A`: if `x` is nilpotent,
`(n : A)` is a unit, and `(1 + x) ^ n = 1`, then `x = 0` (extending
`TauCeti.eq_zero_of_one_add_pow_eq_one_of_sq_eq_zero` to arbitrary nilpotency index). -/
theorem eq_zero_of_isNilpotent_of_one_add_pow_eq_one {A : Type*} [Ring A] {x : A}
    (hx : IsNilpotent x) {n : ℕ} (hn : IsUnit (n : A)) (hpow : (1 + x) ^ n = 1) :
    x = 0 := by
  -- Step 1: factor `(1 + x) ^ n - 1 = x * ((n : A) + x * oneAddPowRem 2 n x) = 0`.
  have hexp := one_add_pow_eq_sum_add_pow_mul_oneAddPowRem 2 n x
  rw [sum_range_succ, sum_range_one, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, pow_zero, mul_one, pow_one, hpow, sq] at hexp
  have hmul : x * ((n : A) + x * oneAddPowRem 2 n x) = 0 := by
    rw [mul_add, (Nat.cast_commute n x).symm.eq]
    calc
      (n : A) * x + x * (x * oneAddPowRem 2 n x)
        = (1 + (n : A) * x + x * x * oneAddPowRem 2 n x) - 1 := by rw [mul_assoc x x]; abel
      _ = 1 - 1 := by rw [← hexp]
      _ = 0 := sub_self 1
  -- Step 2: `x * oneAddPowRem 2 n x` is nilpotent and commutes with `(n : A)`, so the cofactor
  -- `(n : A) + x * oneAddPowRem 2 n x` is a unit.
  have hnil : IsNilpotent (x * oneAddPowRem 2 n x) :=
    (commute_oneAddPowRem 2 n x).isNilpotent_mul_right hx
  have hunit_sum : IsUnit ((n : A) + x * oneAddPowRem 2 n x) :=
    hnil.isUnit_add_left_of_commute hn (Nat.cast_commute n _).symm
  exact hunit_sum.mul_left_eq_zero.mp hmul

end Ring

end NilpotentBinomial

namespace Ring

/-! ### 4. Teichmüller–Witt lifting, Frobenius-lift congruences, and Legendre divisibility -/

section TeichmullerWitt

private lemma exists_pow_prime_sub_pow_prime_eq {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    {x y z : A} (hxy : Commute x y) {m : ℕ} (hm : 1 ≤ m) (hsub : x - y = (p : A) ^ m * z)
    (P : A → Prop) (hPx : P x) (hPy : P y) (hPz : P z)
    (hPnat : ∀ n : ℕ, P n) (hPadd : ∀ {a b}, P a → P b → P (a + b))
    (hPsub : ∀ {a b}, P a → P b → P (a - b)) (hPmul : ∀ {a b}, P a → P b → P (a * b))
    (hPpow : ∀ {a} (n : ℕ), P a → P (a ^ n)) :
    ∃ w : A, P w ∧ x ^ p - y ^ p = (p : A) ^ (m + 1) * w := by
  -- Step 1: expand `x ^ p = ((x - y) + y) ^ p` modulo `(p : A) * (x - y) * y * S`.
  have hcomm_sub : Commute (x - y) y := hxy.sub_left (Commute.refl y)
  have hexp := hcomm_sub.add_pow_prime_eq hp
  rw [sub_add_cancel] at hexp
  let S : A := ∑ k ∈ Ioo 0 p, (x - y) ^ (k - 1) * y ^ (p - k - 1) * (p.choose k / p : ℕ)
  have hPS : P S := by
    refine Finset.sum_induction _ P (fun _ _ ↦ hPadd) (by simpa using hPnat 0) fun k _ ↦ ?_
    exact hPmul (hPmul (hPpow _ (hPsub hPx hPy)) (hPpow _ hPy)) (hPnat _)
  -- Step 2: factor `(p : A) ^ (m + 1)` out of both `(x - y) ^ p` and `(p : A) * (x - y) * y * S`.
  let w : A := (p : A) ^ (m * p - (m + 1)) * z ^ p + z * y * S
  refine ⟨w, hPadd (hPmul (hPpow _ (hPnat p)) (hPpow p hPz)) (hPmul (hPmul hPz hPy) hPS), ?_⟩
  have hmp : m + 1 ≤ m * p := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hpow1 : (x - y) ^ p = (p : A) ^ (m + 1) * ((p : A) ^ (m * p - (m + 1)) * z ^ p) := by
    rw [hsub, ((Nat.cast_commute p z).pow_left m).mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le hmp]
  have hpow2 : (p : A) * (x - y) * y * S = (p : A) ^ (m + 1) * (z * y * S) := by
    rw [hsub, ← mul_assoc (p : A), ← pow_succ', mul_assoc ((p : A) ^ (m + 1)) z,
      mul_assoc ((p : A) ^ (m + 1))]
  calc
    x ^ p - y ^ p = (x - y) ^ p + y ^ p + (p : A) * (x - y) * y * S - y ^ p := by rw [← hexp]
    _ = (x - y) ^ p + (p : A) * (x - y) * y * S := by abel
    _ = (p : A) ^ (m + 1) * w := by rw [hpow1, hpow2, ← mul_add]

/-- Teichmüller–Witt congruence lifting in a unital associative ring `A`: if `p` is prime,
`Commute x y`, `1 ≤ m`, `z` commutes with `x` and `y`, and `x - y = (p : A) ^ m * z`, then for
every `k : ℕ` there exists `w : A` commuting with `x` and `y` such that
`x ^ p ^ k - y ^ p ^ k = (p : A) ^ (m + k) * w`. -/
theorem exists_pow_prime_pow_sub_pow_prime_pow_eq {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    {x y z : A} (hxy : Commute x y) {m : ℕ} (hm : 1 ≤ m)
    (hxz : Commute x z) (hyz : Commute y z) (hsub : x - y = (p : A) ^ m * z) (k : ℕ) :
    ∃ w : A, Commute x w ∧ Commute y w ∧ x ^ p ^ k - y ^ p ^ k = (p : A) ^ (m + k) * w := by
  induction k with
  | zero =>
    refine ⟨z, hxz, hyz, ?_⟩
    simpa using hsub
  | succ k ih =>
    obtain ⟨w, hxw, hyw, hw⟩ := ih
    obtain ⟨w', ⟨hxw', hyw'⟩, hw'⟩ := exists_pow_prime_sub_pow_prime_eq hp
      ((hxy.pow_left (p ^ k)).pow_right (p ^ k)) (Nat.le_add_right_of_le hm) hw
      (fun u ↦ Commute x u ∧ Commute y u)
      ⟨(Commute.refl x).pow_right _, hxy.symm.pow_right _⟩
      ⟨hxy.pow_right _, (Commute.refl y).pow_right _⟩
      ⟨hxw, hyw⟩
      (fun n ↦ ⟨(Nat.cast_commute n x).symm, (Nat.cast_commute n y).symm⟩)
      (fun ha hb ↦ ⟨ha.1.add_right hb.1, ha.2.add_right hb.2⟩)
      (fun ha hb ↦ ⟨ha.1.sub_right hb.1, ha.2.sub_right hb.2⟩)
      (fun ha hb ↦ ⟨ha.1.mul_right hb.1, ha.2.mul_right hb.2⟩)
      (fun n ha ↦ ⟨ha.1.pow_right n, ha.2.pow_right n⟩)
    refine ⟨w', hxw', hyw', ?_⟩
    simpa [pow_succ, pow_mul, Nat.add_assoc] using hw'

/-- Commutative divisibility form of Teichmüller–Witt lifting: if `p` is prime, `1 ≤ m`, and
`(p : R) ^ m ∣ x - y`, then `(p : R) ^ (m + k) ∣ x ^ p ^ k - y ^ p ^ k` for all `k : ℕ`. -/
theorem pow_prime_add_dvd_pow_prime_pow_sub {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {x y : R} {m : ℕ} (hm : 1 ≤ m) (hxy : (p : R) ^ m ∣ x - y) (k : ℕ) :
    (p : R) ^ (m + k) ∣ x ^ p ^ k - y ^ p ^ k := by
  obtain ⟨z, hz⟩ := hxy
  obtain ⟨w, -, -, hw⟩ := exists_pow_prime_pow_sub_pow_prime_pow_eq hp (Commute.all x y) hm
    (Commute.all x z) (Commute.all y z) hz k
  exact ⟨w, hw⟩

end TeichmullerWitt

section FrobeniusLift

/-- Dieudonné–Cartier–Dwork Frobenius-lift congruence: in a commutative ring `R`, if `p` is prime
and `φ : R →+* R` satisfies `∀ a : R, (p : R) ∣ φ a - a ^ p`, then
`(p : R) ^ (k + 1) ∣ φ (a ^ p ^ k) - a ^ p ^ (k + 1)` for all `k : ℕ` and `a : R`. -/
theorem pow_prime_dvd_apply_pow_prime_pow_sub {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {φ : R →+* R} (hφ : ∀ a : R, (p : R) ∣ φ a - a ^ p) (k : ℕ) (a : R) :
    (p : R) ^ (k + 1) ∣ φ (a ^ p ^ k) - a ^ p ^ (k + 1) := by
  have hdvd : (p : R) ^ (1 + k) ∣ (φ a) ^ p ^ k - (a ^ p) ^ p ^ k :=
    pow_prime_add_dvd_pow_prime_pow_sub hp le_rfl (by simpa using hφ a) k
  rw [Nat.add_comm 1 k, ← map_pow, ← pow_mul, ← pow_succ'] at hdvd
  exact hdvd

/-- Iterated Dieudonné–Cartier–Dwork Frobenius-lift congruence: if `φ : R →+* R` lifts the `p`-th
power map modulo a prime `p`, then for every `i ≥ 1`, `k : ℕ`, and `a : R`,
`(p : R) ^ (k + 1) ∣ (φ ^ i) (a ^ p ^ k) - ((φ ^ (i - 1)) a) ^ p ^ (k + 1)`. -/
theorem pow_prime_dvd_pow_apply_pow_prime_pow_sub {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {φ : R →+* R} (hφ : ∀ a : R, (p : R) ∣ φ a - a ^ p) {i : ℕ} (hi : 1 ≤ i) (k : ℕ) (a : R) :
    (p : R) ^ (k + 1) ∣ (φ ^ i) (a ^ p ^ k) - ((φ ^ (i - 1)) a) ^ p ^ (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hcomp : (φ ^ (j + 1)) (a ^ p ^ k) = φ (((φ ^ j) a) ^ p ^ k) := by
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, map_pow]
  rw [Nat.add_sub_cancel, hcomp]
  exact pow_prime_dvd_apply_pow_prime_pow_sub hp hφ k ((φ ^ j) a)

/-- The polynomial Frobenius-lift endomorphism `φ : ℤ[X] →+* ℤ[X]` sending `X ↦ X ^ 2 + 2`, used to
witness the sharpness of the iterate exponent in `pow_prime_dvd_pow_apply_pow_prime_pow_sub`. -/
noncomputable def frobShiftTwoPolyHom : ℤ[X] →+* ℤ[X] :=
  Polynomial.eval₂RingHom (Int.castRingHom ℤ[X]) (X ^ 2 + 2)

/-- `PaperLib.Ring.frobShiftTwoPolyHom` sends the indeterminate `X` to `X ^ 2 + 2`. -/
@[simp, grind =]
theorem frobShiftTwoPolyHom_X : frobShiftTwoPolyHom X = X ^ 2 + 2 := eval₂_X _ _

/-- `PaperLib.Ring.frobShiftTwoPolyHom` fixes integer constant polynomials. -/
theorem frobShiftTwoPolyHom_C (a : ℤ) : frobShiftTwoPolyHom (C a) = C a := by
  rw [eq_intCast, map_intCast]

/-- `PaperLib.Ring.frobShiftTwoPolyHom` lifts the `2`-power Frobenius modulo `2`: for every
`f : ℤ[X]`, `(2 : ℤ[X]) ∣ frobShiftTwoPolyHom f - f ^ 2`. -/
theorem dvd_frobShiftTwoPolyHom_sub_sq (f : ℤ[X]) :
    (2 : ℤ[X]) ∣ frobShiftTwoPolyHom f - f ^ 2 := by
  -- Step 1: the Frobenius-lift congruence locus forms a subring of `ℤ[X]`.
  let S : Subring ℤ[X] :=
    { carrier := {g : ℤ[X] | (2 : ℤ[X]) ∣ frobShiftTwoPolyHom g - g ^ 2}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun {p q} hp hq ↦ by
        change (2 : ℤ[X]) ∣ frobShiftTwoPolyHom (p + q) - (p + q) ^ 2
        have h : frobShiftTwoPolyHom (p + q) - (p + q) ^ 2 =
            (frobShiftTwoPolyHom p - p ^ 2) + (frobShiftTwoPolyHom q - q ^ 2) - 2 * (p * q) := by
          rw [map_add]; ring
        rw [h]
        exact dvd_sub (dvd_add hp hq) (dvd_mul_right 2 (p * q))
      neg_mem' := fun {p} hp ↦ by
        change (2 : ℤ[X]) ∣ frobShiftTwoPolyHom (-p) - (-p) ^ 2
        have h : frobShiftTwoPolyHom (-p) - (-p) ^ 2 =
            -(frobShiftTwoPolyHom p - p ^ 2) - 2 * p ^ 2 := by
          rw [map_neg]; ring
        rw [h]
        exact dvd_sub (dvd_neg.mpr hp) (dvd_mul_right 2 (p ^ 2))
      mul_mem' := fun {p q} hp hq ↦ by
        change (2 : ℤ[X]) ∣ frobShiftTwoPolyHom (p * q) - (p * q) ^ 2
        have h : frobShiftTwoPolyHom (p * q) - (p * q) ^ 2 =
            frobShiftTwoPolyHom p * (frobShiftTwoPolyHom q - q ^ 2) +
              q ^ 2 * (frobShiftTwoPolyHom p - p ^ 2) := by
          rw [map_mul]; ring
        rw [h]
        exact dvd_add (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _) }
  -- Step 2: check membership on integer constants and `X`, then induct over monomials.
  change f ∈ S
  refine Polynomial.induction_on' f (fun p q hp hq ↦ S.add_mem hp hq) fun n a ↦ ?_
  have hX : (X : ℤ[X]) ∈ S := by
    change (2 : ℤ[X]) ∣ frobShiftTwoPolyHom X - X ^ 2
    rw [frobShiftTwoPolyHom_X, add_sub_cancel_left]
  have ha : (C a : ℤ[X]) ∈ S := by
    rw [eq_intCast]
    exact intCast_mem S a
  rw [← C_mul_X_pow_eq_monomial]
  exact S.mul_mem ha (S.pow_mem hX n)

/-- Sharpness of Dieudonné–Cartier–Dwork congruences on `ℤ[X]`: `(4 : ℤ[X])` does not divide
`(frobShiftTwoPolyHom ^ 2) X - X ^ 4 = 4 * X ^ 2 + 6` (whose evaluation at `0` equals `6`). -/
theorem not_four_dvd_frobShiftTwoPolyHom_sq_X :
    ¬ ((4 : ℤ[X]) ∣ (frobShiftTwoPolyHom ^ 2) X - X ^ 4) := by
  rintro ⟨q, hq⟩
  have heval : (frobShiftTwoPolyHom ^ 2) X - X ^ 4 = 4 * X ^ 2 + 6 := by
    rw [sq, RingHom.mul_def, RingHom.comp_apply, frobShiftTwoPolyHom_X, map_add, map_pow,
      frobShiftTwoPolyHom_X, map_ofNat]
    ring
  rw [heval] at hq
  have h0 := congrArg (eval 0) hq
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
  omega

/-- Constant-polynomial sharpness witness: `(4 : ℤ[X])` also fails to divide
`(frobShiftTwoPolyHom ^ 2) 2 - 2 ^ 4 = -14`. -/
theorem not_four_dvd_frobShiftTwoPolyHom_sq_two :
    ¬ ((4 : ℤ[X]) ∣ (frobShiftTwoPolyHom ^ 2) 2 - 2 ^ 4) := by
  rintro ⟨q, hq⟩
  have heval : (frobShiftTwoPolyHom ^ 2) 2 - (2 : ℤ[X]) ^ 4 = -14 := by
    rw [sq, RingHom.mul_def, RingHom.comp_apply, map_ofNat, map_ofNat]
    ring
  rw [heval] at hq
  have h0 := congrArg (eval 0) hq
  simp only [eval_neg, eval_mul, eval_ofNat] at h0
  omega

end FrobeniusLift

section LegendreFactorial

/-- Exact Legendre factorial divisibility in a commutative semiring `R`: if `p` is prime,
`(p : R) ∣ s`, and every natural number coprime to `p` maps to a unit in `R`, then
`(n.factorial : R) ∣ s ^ (n.factorial.factorization p)` for every `n : ℕ`. -/
theorem natCast_factorial_dvd_pow_factorization {R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) {s : R} (hs : (p : R) ∣ s) (hR : ∀ m : ℕ, p.Coprime m → IsUnit (m : R))
    (n : ℕ) :
    (n.factorial : R) ∣ s ^ (n.factorial.factorization p) := by
  obtain ⟨k, m, hm, hfac⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p hp.one_lt.ne'
  have hm0 : m ≠ 0 := fun h0 ↦ n.factorial_ne_zero (by rw [hfac, h0, mul_zero])
  have hk : n.factorial.factorization p = k := by
    rw [hfac, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  rw [hk, hfac, Nat.cast_mul, Nat.cast_pow,
    (hR m (hp.coprime_iff_not_dvd.2 hm)).mul_right_dvd]
  exact pow_dvd_pow_of_dvd hs k

/-- Coarse Legendre factorial divisibility in a commutative semiring `R`: under the same
hypotheses, `(n.factorial : R) ∣ s ^ n` for every `n : ℕ`. -/
theorem natCast_factorial_dvd_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) {s : R}
    (hs : (p : R) ∣ s) (hR : ∀ m : ℕ, p.Coprime m → IsUnit (m : R)) (n : ℕ) :
    (n.factorial : R) ∣ s ^ n := by
  have hle : n.factorial.factorization p ≤ n :=
    (Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self n (p - 1))
  exact (natCast_factorial_dvd_pow_factorization hp hs hR n).trans (pow_dvd_pow s hle)

end LegendreFactorial

end Ring

/-! ### 5. Faithful quotient actions, invariant subring lattices, and finite norm-trace maps -/

namespace MulSemiringAction

section FaithfulQuotient

variable {G S : Type*} [Group G] [Semiring S] [MulSemiringAction G S]

/-- A group action by semiring automorphisms on `S` is faithful if and only if the kernel of
`MulSemiringAction.toRingAut G S` is trivial. -/
theorem faithfulSMul_iff_ker_toRingAut_eq_bot :
    FaithfulSMul G S ↔ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S) = ⊥ := by
  refine ⟨fun h ↦ @TauCeti.MulSemiringAction.ker_toRingAut_eq_bot G _ S _ _ h,
    fun hker ↦ ⟨fun {g₁ g₂} hg ↦ ?_⟩⟩
  have hmem : g₁⁻¹ * g₂ ∈ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S) := by
    rw [TauCeti.MulSemiringAction.mem_ker_toRingAut_iff]
    intro x
    rw [mul_smul, inv_smul_eq_iff, hg]
  rw [hker, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hmem

/-- The quotient `G ⧸ MonoidHom.ker (MulSemiringAction.toRingAut G S)` inherits a canonical action
by semiring automorphisms on `S` (scoped in `PaperLib.MulSemiringAction`). -/
scoped instance instMulSemiringActionQuotientKerToRingAut :
    MulSemiringAction (G ⧸ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S)) S where
  smul := Quotient.lift (fun (g : G) (s : S) ↦ g • s) fun a b hab ↦ by
    funext s
    have hmem : a⁻¹ * b ∈ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S) :=
      QuotientGroup.leftRel_apply.mp hab
    have hfix : (a⁻¹ * b) • s = s :=
      TauCeti.MulSemiringAction.mem_ker_toRingAut_iff.mp hmem s
    calc
      a • s = a • ((a⁻¹ * b) • s) := congrArg (a • ·) hfix.symm
      _ = b • s := by rw [← mul_smul, mul_inv_cancel_left]
  one_smul s := one_smul G s
  mul_smul := Quotient.ind₂ fun _ _ _ ↦ mul_smul _ _ _
  smul_zero := Quotient.ind fun _ ↦ smul_zero _
  smul_add := Quotient.ind fun _ _ _ ↦ smul_add _ _ _
  smul_one := Quotient.ind fun _ ↦ smul_one _
  smul_mul := Quotient.ind fun _ _ _ ↦ MulSemiringAction.smul_mul _ _ _

/-- Action of a coset `QuotientGroup.mk g` on `S` via `instMulSemiringActionQuotientKerToRingAut`
agrees with `g • s`. -/
@[scoped simp, scoped grind =]
theorem quotientKerToRingAut_mk_smul (g : G) (s : S) :
    (QuotientGroup.mk g :
      G ⧸ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S)) • s = g • s := rfl

/-- The descended action of `G ⧸ MonoidHom.ker (MulSemiringAction.toRingAut G S)` on `S` is
faithful (scoped in `PaperLib.MulSemiringAction`). -/
scoped instance instFaithfulSMulQuotientKerToRingAut :
    FaithfulSMul (G ⧸ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S)) S where
  eq_of_smul_eq_smul {q₁ q₂} hq := by
    revert hq
    refine Quotient.inductionOn₂ q₁ q₂ fun a b hq ↦ ?_
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    rw [TauCeti.MulSemiringAction.mem_ker_toRingAut_iff]
    intro s
    rw [mul_smul, inv_smul_eq_iff]
    exact (hq s).symm

end FaithfulQuotient

section MultiGeneratorOrbit

variable {G R S : Type*} [Monoid G] [CommSemiring R] [Semiring S]
  [MulSemiringAction G S] [Algebra R S] [SMulCommClass G R S]

/-- Multi-generator orbit faithfulness: if `G` acts faithfully by `R`-algebra endomorphisms on `S`
and `Algebra.adjoin R X = ⊤`, then restricting the action to `X` injects `G` into `X → S`. -/
theorem smul_restrict_injective_of_adjoin_eq_top [FaithfulSMul G S] {X : Set S}
    (hX : Algebra.adjoin R X = ⊤) :
    Function.Injective (fun (g : G) (x : X) ↦ g • (x : S)) := by
  intro g₁ g₂ h
  refine _root_.MulSemiringAction.toAlgHom_injective R S ?_
  refine AlgHom.ext_of_adjoin_eq_top hX fun x hx ↦ ?_
  exact congr_fun h ⟨x, hx⟩

end MultiGeneratorOrbit

end MulSemiringAction

namespace FixedPoints

section GaloisFixedSubring

/-- Inclusion of submonoids reverses inclusion of fixed-point subsemirings. -/
theorem subsemiring_antitone {M S : Type*} [Monoid M] [Semiring S] [MulSemiringAction M S]
    {H₁ H₂ : Submonoid M} (h : H₁ ≤ H₂) :
    _root_.FixedPoints.subsemiring S H₂ ≤ _root_.FixedPoints.subsemiring S H₁ :=
  fun _ hx ⟨m, hm⟩ ↦ hx ⟨m, h hm⟩

variable {G R : Type*} [Group G] [Ring R] [MulSemiringAction G R]

/-- Inclusion of subgroups reverses inclusion of fixed-point subrings. -/
theorem subring_antitone {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    _root_.FixedPoints.subring R H₂ ≤ _root_.FixedPoints.subring R H₁ :=
  fun _ hx ⟨g, hg⟩ ↦ hx ⟨g, h hg⟩

/-- For any normal subgroup `N` of `G` acting on a ring `R`, `FixedPoints.subring R N` is
`G`-invariant (scoped in `PaperLib.FixedPoints`). -/
scoped instance instIsInvariantSubring (N : Subgroup G) [N.Normal] :
    IsInvariantSubring G (_root_.FixedPoints.subring R N) where
  smul_mem g {x} hx := fun n ↦ by
    change (n : G) • (g • x) = g • x
    have hconj : g⁻¹ * (n : G) * g ∈ N := Subgroup.Normal.conj_mem' ‹N.Normal› (n : G) n.2 g
    have hfix : (g⁻¹ * (n : G) * g) • x = x := hx ⟨g⁻¹ * (n : G) * g, hconj⟩
    calc
      (n : G) • (g • x) = (g * (g⁻¹ * (n : G) * g)) • x := by
        rw [← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      _ = g • ((g⁻¹ * (n : G) * g) • x) := mul_smul _ _ _
      _ = g • x := by rw [hfix]

/-- For any normal subgroup `N` of `G` acting on a ring `R`, `G ⧸ N` acts by ring automorphisms on
`FixedPoints.subring R N` (scoped in `PaperLib.FixedPoints`). -/
scoped instance instMulSemiringActionQuotientSubring (N : Subgroup G) [N.Normal] :
    MulSemiringAction (G ⧸ N) (_root_.FixedPoints.subring R N) where
  smul := Quotient.lift (fun (g : G) (x : _root_.FixedPoints.subring R N) ↦ g • x)
    fun a b hab ↦ by
      ext x
      have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
      have hfix : (a⁻¹ * b) • (x : R) = (x : R) := x.2 ⟨a⁻¹ * b, hmem⟩
      change a • (x : R) = b • (x : R)
      calc
        a • (x : R) = a • ((a⁻¹ * b) • (x : R)) := congrArg (a • ·) hfix.symm
        _ = b • (x : R) := by rw [← mul_smul, mul_inv_cancel_left]
  one_smul x := Subtype.ext (one_smul G (x : R))
  mul_smul := Quotient.ind₂ fun _ _ _ ↦ Subtype.ext (mul_smul _ _ _)
  smul_zero := Quotient.ind fun _ ↦ Subtype.ext (smul_zero _)
  smul_add := Quotient.ind fun _ _ _ ↦ Subtype.ext (smul_add _ _ _)
  smul_one := Quotient.ind fun _ ↦ Subtype.ext (smul_one _)
  smul_mul := Quotient.ind fun _ _ _ ↦ Subtype.ext (MulSemiringAction.smul_mul _ _ _)

/-- Action of a coset `QuotientGroup.mk g` on `FixedPoints.subring R N` agrees with `g • x`. -/
@[scoped simp, scoped grind =]
theorem quotientSubring_mk_smul (N : Subgroup G) [N.Normal]
    (g : G) (x : _root_.FixedPoints.subring R N) :
    ((QuotientGroup.mk g : G ⧸ N) • x : _root_.FixedPoints.subring R N) = g • x := rfl

/-- An element `x : FixedPoints.subring R N` is fixed by `G ⧸ N` if and only if `(x : R)` is fixed
by `G`. -/
@[scoped grind =]
theorem mem_subring_quotient_iff (N : Subgroup G) [N.Normal] (x : _root_.FixedPoints.subring R N) :
    x ∈ _root_.FixedPoints.subring (_root_.FixedPoints.subring R N) (G ⧸ N) ↔
      (x : R) ∈ _root_.FixedPoints.subring R G := by
  constructor
  · intro hx g
    exact congrArg Subtype.val (hx (QuotientGroup.mk g))
  · intro hx q
    refine QuotientGroup.induction_on q fun g ↦ Subtype.ext (hx g)

/-- Galois fixed-subring transitivity `(R^N)^{G/N} = R^G` inside `Subring R`. -/
theorem map_subtype_subring_quotient (N : Subgroup G) [N.Normal] :
    (_root_.FixedPoints.subring (_root_.FixedPoints.subring R N) (G ⧸ N)).map
        (_root_.FixedPoints.subring R N).subtype =
      _root_.FixedPoints.subring R G := by
  ext r
  simp only [Subring.mem_map, Subring.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_subring_quotient_iff N x).mp hx
  · intro hr
    refine ⟨⟨r, fun n ↦ hr n.1⟩, ?_, rfl⟩
    exact (mem_subring_quotient_iff N _).mpr hr

end GaloisFixedSubring

end FixedPoints

namespace MulSemiringAction

section FiniteNormTrace

variable (G R : Type*) [Group G] [Fintype G] [CommSemiring R] [MulSemiringAction G R]

/-- The bundled `R^G`-linear trace `R →ₗ[FixedPoints.subsemiring R G] FixedPoints.subsemiring R G`
sending `x ↦ ∑ g : G, g • x`. -/
def algTrace : R →ₗ[FixedPoints.subsemiring R G] FixedPoints.subsemiring R G where
  toFun x := ⟨∑ g : G, g • x, fun h ↦ by
    change h • ∑ g : G, g • x = ∑ g : G, g • x
    rw [Finset.smul_sum]; simp_rw [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl⟩
  map_add' x y := Subtype.ext <| by simp [smul_add, sum_add_distrib]
  map_smul' c x := Subtype.ext <| by
    change ∑ g : G, g • ((c : R) * x) = (c : R) * ∑ g : G, g • x
    rw [mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [smul_mul', c.2 g]

/-- Coercing `PaperLib.MulSemiringAction.algTrace G R x` to `R` yields `∑ g : G, g • x`. -/
@[simp, grind =]
theorem coe_algTrace (x : R) : (algTrace G R x : R) = ∑ g : G, g • x := by rfl

/-- `PaperLib.MulSemiringAction.algTrace G R` is invariant under the `G`-action. -/
@[simp, grind =]
theorem algTrace_smul (g : G) (x : R) : algTrace G R (g • x) = algTrace G R x := by
  ext
  change ∑ h : G, h • (g • x) = ∑ h : G, h • x
  simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl

/-- On `c : FixedPoints.subsemiring R G`, `algTrace G R` multiplies by `Fintype.card G`. -/
@[simp, grind =]
theorem algTrace_coe (c : FixedPoints.subsemiring R G) :
    algTrace G R (c : R) = Fintype.card G • c := by
  ext
  change ∑ g : G, g • (c : R) = (Fintype.card G : ℕ) • (c : R)
  have hsum : ∑ g : G, g • (c : R) = ∑ _g : G, (c : R) := sum_congr rfl fun g _ ↦ c.2 g
  rw [hsum, sum_const, card_univ]

/-- The bundled multiplicative norm homomorphism `R →* FixedPoints.subsemiring R G` sending
`x ↦ ∏ g : G, g • x`. -/
def algNorm : R →* FixedPoints.subsemiring R G where
  toFun x := ⟨∏ g : G, g • x, fun h ↦ Finset.smul_prod_perm x h⟩
  map_one' := Subtype.ext <| by simp
  map_mul' x y := Subtype.ext <| by
    change ∏ g : G, g • (x * y) = (∏ g : G, g • x) * ∏ g : G, g • y
    simp [smul_mul', prod_mul_distrib]

/-- Coercing `PaperLib.MulSemiringAction.algNorm G R x` to `R` yields `∏ g : G, g • x`. -/
@[simp, grind =]
theorem coe_algNorm (x : R) : (algNorm G R x : R) = ∏ g : G, g • x := by rfl

/-- `PaperLib.MulSemiringAction.algNorm G R` is invariant under the `G`-action. -/
@[simp, grind =]
theorem algNorm_smul (g : G) (x : R) : algNorm G R (g • x) = algNorm G R x := by
  ext
  change ∏ h : G, h • (g • x) = ∏ h : G, h • x
  simp_rw [smul_smul]
  exact Fintype.prod_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl

/-- On `c : FixedPoints.subsemiring R G`, `algNorm G R` raises `c` to the `Fintype.card G`-th
power. -/
@[simp, grind =]
theorem algNorm_coe (c : FixedPoints.subsemiring R G) :
    algNorm G R (c : R) = c ^ Fintype.card G := by
  ext
  change ∏ g : G, g • (c : R) = (c : R) ^ Fintype.card G
  have hprod : ∏ g : G, g • (c : R) = ∏ _g : G, (c : R) := prod_congr rfl fun g _ ↦ c.2 g
  rw [hprod, prod_const, card_univ]

variable {G R}

/-- Serre's prime-order invariant-ideal norm expansion in terms of `algNorm` and `algTrace`: when
`(Nat.card G).Prime` and `I : Ideal R` is `G`-invariant, every `x ∈ I` admits `y ∈ I ^ 2` such
that `(algNorm G R (1 + x) : R) = 1 + algTrace G R x + algTrace G R y + algNorm G R x`. -/
theorem exists_coe_algNorm_one_add_eq_of_prime_card (hG : (Nat.card G).Prime)
    {I : Ideal R} (hI : ∀ g : G, ∀ z ∈ I, g • z ∈ I) {x : R} (hx : x ∈ I) :
    ∃ y ∈ I ^ 2,
      (algNorm G R (1 + x) : R) =
        1 + (algTrace G R x : R) + (algTrace G R y : R) + (algNorm G R x : R) := by
  obtain ⟨y, hy, hprod⟩ :=
    TauCeti.MulSemiringAction.exists_prod_one_add_smul_eq_of_prime_card G hG x
  have horb : Ideal.span (MulAction.orbit G x) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨g, rfl⟩
    exact hI g x hx
  refine ⟨y, Ideal.pow_right_mono horb 2 hy, ?_⟩
  rw [coe_algNorm, coe_algTrace, coe_algTrace, coe_algNorm]
  simpa only [smul_add, smul_one] using hprod

end FiniteNormTrace

section PermPi

/-- Coordinate permutation action `(σ • f) i = f (σ⁻¹ i)` of `Equiv.Perm ι` on `ι → R`
(scoped in `PaperLib.MulSemiringAction`). -/
scoped instance instMulSemiringActionPermPi {ι R : Type*} [Semiring R] :
    MulSemiringAction (Equiv.Perm ι) (ι → R) where
  smul σ f i := f (σ⁻¹ i)
  one_smul _ := rfl
  mul_smul σ τ f := funext fun i ↦ by change f ((σ * τ)⁻¹ i) = f (τ⁻¹ (σ⁻¹ i)); simp
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Coordinatewise evaluation of `instMulSemiringActionPermPi`: `(σ • f) i = f (σ⁻¹ i)`. -/
@[scoped simp, scoped grind =]
theorem perm_smul_pi_apply {ι R : Type*} [Semiring R] (σ : Equiv.Perm ι) (f : ι → R) (i : ι) :
    (σ • f) i = f (σ⁻¹ i) := rfl

/-- Over any nontrivial semiring `R`, the coordinate permutation action of `Equiv.Perm ι` on
`ι → R` is faithful (scoped in `PaperLib.MulSemiringAction`). -/
scoped instance instFaithfulSMulPermPi {ι R : Type*} [Semiring R] [Nontrivial R] :
    FaithfulSMul (Equiv.Perm ι) (ι → R) where
  eq_of_smul_eq_smul {σ τ} h := by
    classical
    refine Equiv.ext fun i ↦ ?_
    let f : ι → R := fun j ↦ if j = i then 1 else 0
    have hf := congr_fun (h f) (σ i)
    change (if σ⁻¹ (σ i) = i then (1 : R) else 0) =
      (if τ⁻¹ (σ i) = i then (1 : R) else 0) at hf
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hf
    split_ifs at hf with h1 hτ
    · exact (τ.apply_symm_apply (σ i)).symm.trans (congrArg τ hτ)
    · exact False.elim (one_ne_zero hf)
    · exact False.elim (h1 rfl)
    · exact False.elim (h1 rfl)

end PermPi

section Examples

-- Non-vacuity witness for `exists_coe_algNorm_one_add_eq_of_prime_card` via `Equiv.Perm (Fin 2)`
-- swapping coordinates on `Fin 2 → ℤ`.
example :
    (Nat.card (Equiv.Perm (Fin 2))).Prime ∧
      FaithfulSMul (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) ∧
      ∃ (I : Ideal (Fin 2 → ℤ)) (x : Fin 2 → ℤ),
        I ≠ ⊥ ∧ I ≠ ⊤ ∧ (∀ σ : Equiv.Perm (Fin 2), ∀ z ∈ I, σ • z ∈ I) ∧ x ∈ I ∧
          (algTrace (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) x : Fin 2 → ℤ) ≠ 0 ∧
          ∃ y ∈ I ^ 2,
            (algNorm (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) (1 + x) : Fin 2 → ℤ) =
              1 + (algTrace (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) x : Fin 2 → ℤ) +
                (algTrace (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) y : Fin 2 → ℤ) +
                (algNorm (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) x : Fin 2 → ℤ) := by
  have hprime : (Nat.card (Equiv.Perm (Fin 2))).Prime := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hstab : ∀ σ : Equiv.Perm (Fin 2), ∀ z ∈ Ideal.span {(2 : Fin 2 → ℤ)},
      σ • z ∈ Ideal.span {(2 : Fin 2 → ℤ)} := by
    intro σ z hz
    rw [Ideal.mem_span_singleton] at hz ⊢
    obtain ⟨c, rfl⟩ := hz
    exact ⟨σ • c, funext fun i ↦ by simp [perm_smul_pi_apply]⟩
  have hx : (![2, 0] : Fin 2 → ℤ) ∈ Ideal.span {(2 : Fin 2 → ℤ)} := by
    rw [Ideal.mem_span_singleton]
    exact ⟨![1, 0], funext fun i ↦ by fin_cases i <;> simp⟩
  refine ⟨hprime, inferInstance, Ideal.span {(2 : Fin 2 → ℤ)}, ![2, 0], ?_, ?_, hstab, hx, ?_,
    exists_coe_algNorm_one_add_eq_of_prime_card hprime hstab hx⟩
  · intro hbot
    have hmem : (2 : Fin 2 → ℤ) ∈ (⊥ : Ideal (Fin 2 → ℤ)) :=
      hbot ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_bot] at hmem
    have h0 := congr_fun hmem 0
    norm_num at h0
  · intro htop
    have hmem : (1 : Fin 2 → ℤ) ∈ Ideal.span {(2 : Fin 2 → ℤ)} := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h0 := congr_fun hc 0
    change (1 : ℤ) = 2 * c 0 at h0
    omega
  · intro htr
    have h0 := congr_fun htr 0
    rw [coe_algTrace, Fintype.sum_apply, Pi.zero_apply] at h0
    have hsum : (∑ σ : Equiv.Perm (Fin 2), (σ • (![2, 0] : Fin 2 → ℤ)) 0) = 2 := by decide
    omega

end Examples

end MulSemiringAction

end PaperLib
