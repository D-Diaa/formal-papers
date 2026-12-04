module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Strong Lucas Pseudoprimes and Division-Free Binary Lucas Evaluation

This file develops integer-cast transport, companion odd-multiple divisibility, dyadic product
expansion, and division-free $O(\log k)$ binary evaluation for the Lucas sequences
`LinearRecurrence.lucasU` and `LinearRecurrence.lucasV` under standard Lean axioms, together with a
modular `ℕ × ℕ` binary evaluator `Nat.lucasModPair`, the standard and Baillie--PSW / Selfridge
strong Lucas congruence, probable prime, and pseudoprime predicates, automatic coprimality
$\gcd(n, 2 Q D) = 1$, a verified computable strong Lucas decision procedure, prime soundness via
quadratic algebras over `ZMod p`, and classical separation witnesses ($323$, $5459$, and $5777$).

## Main definitions

* `LinearRecurrence.lucasFastPair`: division-free $O(\log k)$ binary evaluator returning
  `(lucasU p q k, lucasU p q (k + 1))` over any commutative ring.
* `Nat.lucasModPair`: modular binary Lucas pair evaluator reducing modulo `n` at every step on
  `ℕ × ℕ`.
* `Nat.IsStrongLucasCongruent`, `Nat.IsStrongLucasProbablePrime`, `Nat.IsStrongLucasPseudoprime`,
  `Nat.IsLucasProbablePrime`, `Nat.IsLucasPseudoprime`, `Nat.decideStrongLucasCongruent`:
  standard and strong Lucas congruence, probable prime, and pseudoprime predicates together with a
  verified fast Boolean decision procedure.

## Main results

* `LinearRecurrence.intCast_lucasU`, `LinearRecurrence.intCast_lucasV`: integer-cast transport for
  Lucas sequences.
* `LinearRecurrence.lucasV_dvd_lucasV_two_mul_add_one_mul`,
  `LinearRecurrence.lucasV_dvd_lucasV_mul_of_odd`, `LinearRecurrence.lucasU_mul_two_pow`:
  companion odd-multiple divisibility $V_k \mid V_{(2t + 1)k}$ and dyadic product identity
  `U_{d * 2 ^ s} = U_d * ∏ r ∈ Finset.range s, V_{d * 2 ^ r}`.
* `LinearRecurrence.lucasFastPair_eq`, `LinearRecurrence.lucasV_eq_of_lucasFastPair`: correctness
  of the division-free binary evaluator over any commutative ring.
* `Nat.natCast_lucasModPair_fst`, `Nat.natCast_lucasModPair_snd`, `Nat.lucasModPair_fst_lt`,
  `Nat.lucasModPair_fst_eq_val`: correctness and canonical reduction bounds for `Nat.lucasModPair`.
* `Nat.decideStrongLucasCongruent_eq_true_iff`,
  `Nat.IsStrongLucasCongruent.lucasU_add_one_eq_zero`,
  `Nat.IsStrongLucasProbablePrime.isLucasProbablePrime`,
  `Nat.IsStrongLucasPseudoprime.isLucasPseudoprime`: decision-procedure soundness/completeness and
  implication from strong to standard Lucas classes.
* `Nat.IsLucasProbablePrime.isCoprime_two_mul_Q_mul_disc`,
  `Nat.IsLucasProbablePrime.gcd_two_mul_Q_mul_disc_eq_one`,
  `Nat.IsStrongLucasProbablePrime.isCoprime_two_mul_Q_mul_disc`,
  `Nat.IsStrongLucasProbablePrime.gcd_two_mul_Q_mul_disc_eq_one`: automatic coprimality
  $\gcd(n, 2 Q (P^2 - 4 Q)) = 1$ for standard and strong Lucas probable primes.
* `Nat.Prime.lucasU_add_one_eq_zero_of_jacobiSym_eq_neg_one`,
  `Nat.Prime.isStrongLucasProbablePrime`: prime soundness for odd primes `p` with
  `jacobiSym (P ^ 2 - 4 * Q) p = -1`.
* `Nat.lucasU_323_dvd_and_not_isStrongLucasPseudoprime`, `Nat.isStrongLucasPseudoprime_5459`,
  `Nat.isStrongLucasPseudoprime_5777`: classical witnesses separating standard and strong Lucas
  pseudoprimes and both branches of the strong Lucas congruence.

## References

* R. Baillie and S. S. Wagstaff, Jr., *Lucas pseudoprimes*, Mathematics of Computation **35**
  (1980), no. 152, 1391--1417, DOI:10.1090/s0025-5718-1980-0583518-6.
* C. Pomerance, J. L. Selfridge, and S. S. Wagstaff, Jr., *The pseudoprimes to 25 * 10^9*,
  Mathematics of Computation **35** (1980), no. 151, 1003--1026,
  DOI:10.1090/s0025-5718-1980-0572872-7.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  **138**, Springer, 1993, DOI:10.1007/978-3-662-02945-9.
* P. Ribenboim, *The New Book of Prime Number Records*, Springer, 1996,
  DOI:10.1007/978-1-4612-0759-7.

## Tags

lucas sequence, strong lucas pseudoprime, baillie-psw, probable prime, binary evaluation
-/

public section

namespace LinearRecurrence

section BinaryProductAndFastPair

variable {R : Type*} [CommRing R]

/-- Casting `lucasU P Q n` from `ℤ` into any commutative ring `R` evaluates `lucasU` at the cast
parameters `(P : R)` and `(Q : R)`. -/
@[simp, grind =]
theorem intCast_lucasU (P Q : ℤ) (n : ℕ) :
    ((lucasU P Q n : ℤ) : R) = lucasU (P : R) (Q : R) n := by
  simpa using map_lucasU (Int.castRingHom R) P Q n

/-- Casting `lucasV P Q n` from `ℤ` into any commutative ring `R` evaluates `lucasV` at the cast
parameters `(P : R)` and `(Q : R)`. -/
@[simp, grind =]
theorem intCast_lucasV (P Q : ℤ) (n : ℕ) :
    ((lucasV P Q n : ℤ) : R) = lucasV (P : R) (Q : R) n := by
  simpa using map_lucasV (Int.castRingHom R) P Q n

private lemma lucasV_add_two_mul (p q : R) (k n : ℕ) :
    lucasV p q ((n + 2) * k) =
      lucasV p q ((n + 1) * k) * lucasV p q k - q ^ k * lucasV p q (n * k) := by
  let α : QuadraticAlgebra R (-q) p := ⟨0, 1⟩
  let β : QuadraticAlgebra R (-q) p := ⟨p, -1⟩
  have hsum : α + β = algebraMap R (QuadraticAlgebra R (-q) p) p := by
    ext <;> simp [α, β]
  have hprod : α * β = algebraMap R (QuadraticAlgebra R (-q) p) q := by
    ext <;> simp [α, β]
  have hV (m : ℕ) :
      algebraMap R (QuadraticAlgebra R (-q) p) (lucasV p q (m * k)) =
        (α ^ k) ^ m + (β ^ k) ^ m := by
    rw [map_lucasV, ← hsum, ← hprod, lucasV_eq_add_pow, mul_comm m k, pow_mul, pow_mul]
  have hV1 : algebraMap R (QuadraticAlgebra R (-q) p) (lucasV p q k) = α ^ k + β ^ k := by
    simpa using hV 1
  have halg :
      algebraMap R (QuadraticAlgebra R (-q) p) (lucasV p q ((n + 2) * k)) =
        algebraMap R (QuadraticAlgebra R (-q) p)
          (lucasV p q ((n + 1) * k) * lucasV p q k - q ^ k * lucasV p q (n * k)) := by
    rw [map_sub, map_mul, map_mul, map_pow, ← hprod, mul_pow, hV (n + 2), hV (n + 1), hV n, hV1]
    ring
  exact congrArg QuadraticAlgebra.re halg

/-- **Divisibility along odd multiples for `lucasV`.** Over any commutative ring `R` and all
`k, t : ℕ`, `lucasV p q k` divides `lucasV p q ((2 * t + 1) * k)`. -/
theorem lucasV_dvd_lucasV_two_mul_add_one_mul (p q : R) (k t : ℕ) :
    lucasV p q k ∣ lucasV p q ((2 * t + 1) * k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hidx : (2 * (t + 1) + 1) * k = (2 * t + 1 + 2) * k := by ring
    rw [hidx, lucasV_add_two_mul]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right ih _)

/-- **Divisibility along odd multiples for `lucasV` (symmetric form).** Over any commutative ring
`R`, if `m` is odd then `lucasV p q k` divides `lucasV p q (k * m)`. -/
theorem lucasV_dvd_lucasV_mul_of_odd (p q : R) (k : ℕ) {m : ℕ} (hm : Odd m) :
    lucasV p q k ∣ lucasV p q (k * m) := by
  rcases hm with ⟨t, rfl⟩
  rw [mul_comm k (2 * t + 1)]
  exact lucasV_dvd_lucasV_two_mul_add_one_mul p q k t

/-- **Dyadic product expansion for `lucasU`.** Over any commutative ring `R`,
`U_{d * 2 ^ s} = U_d * ∏ r ∈ Finset.range s, V_{d * 2 ^ r}`. -/
theorem lucasU_mul_two_pow (p q : R) (d s : ℕ) :
    lucasU p q (d * 2 ^ s) = lucasU p q d * ∏ r ∈ Finset.range s, lucasV p q (d * 2 ^ r) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hidx : d * 2 ^ (s + 1) = 2 * (d * 2 ^ s) := by ring
    rw [hidx, lucasU_two_mul, ih, Finset.prod_range_succ, mul_assoc]

/-- Division-free $O(\log k)$ binary evaluator returning `(lucasU p q k, lucasU p q (k + 1))`
over any commutative ring `R` via `Nat.binaryRec`. -/
@[expose] def lucasFastPair (p q : R) (k : ℕ) : R × R :=
  Nat.binaryRec (0, 1)
    (fun bit _ ab ↦
      let u0 := ab.1 * (2 * ab.2 - p * ab.1)
      let u1 := ab.2 ^ 2 - q * ab.1 ^ 2
      if bit then (u1, p * u1 - q * u0) else (u0, u1))
    k

/-- Explicit `Nat.binaryRec` representation of `lucasFastPair`. -/
theorem lucasFastPair_def (p q : R) (k : ℕ) :
    lucasFastPair p q k =
      Nat.binaryRec (0, 1)
        (fun bit _ ab ↦
          let u0 := ab.1 * (2 * ab.2 - p * ab.1)
          let u1 := ab.2 ^ 2 - q * ab.1 ^ 2
          if bit then (u1, p * u1 - q * u0) else (u0, u1))
        k :=
  rfl

/-- `lucasFastPair p q k` computes the consecutive Lucas pair
`(lucasU p q k, lucasU p q (k + 1))` over any commutative ring `R`. -/
@[simp, grind =]
theorem lucasFastPair_eq (p q : R) (k : ℕ) :
    lucasFastPair p q k = (lucasU p q k, lucasU p q (k + 1)) := by
  rw [lucasFastPair_def]
  refine Nat.binaryRec ?_ ?_ k
  · simp
  · intro bit m ih
    rw [Nat.binaryRec_eq _ _ (Or.inl (by simp)), ih]
    have hu0 : lucasU p q m * (2 * lucasU p q (m + 1) - p * lucasU p q m) =
        lucasU p q (2 * m) := by
      have hv : 2 * lucasU p q (m + 1) - p * lucasU p q m = lucasV p q m := by
        rw [two_mul_lucasU_succ]
        ring
      rw [hv, lucasU_two_mul]
    have hu1 : lucasU p q (m + 1) ^ 2 - q * lucasU p q m ^ 2 = lucasU p q (2 * m + 1) := by
      have hidx : 2 * m + 1 = m + m + 1 := by omega
      rw [hidx, lucasU_add_one p q m m]
      ring
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.bit_false_apply, hu0, hu1]
    · simp only [↓reduceIte, Nat.bit_true_apply, hu0, hu1, ← lucasU_add_two p q (2 * m)]

/-- First projection of `lucasFastPair p q k`. -/
theorem lucasFastPair_fst (p q : R) (k : ℕ) :
    (lucasFastPair p q k).1 = lucasU p q k := by
  simp

/-- Second projection of `lucasFastPair p q k`. -/
theorem lucasFastPair_snd (p q : R) (k : ℕ) :
    (lucasFastPair p q k).2 = lucasU p q (k + 1) := by
  simp

/-- Companion sequence `lucasV p q k` recovered division-freely from `lucasFastPair p q k`. -/
theorem lucasV_eq_of_lucasFastPair (p q : R) (k : ℕ) :
    2 * (lucasFastPair p q k).2 - p * (lucasFastPair p q k).1 = lucasV p q k := by
  rw [lucasFastPair_eq, two_mul_lucasU_succ]
  ring

end BinaryProductAndFastPair

end LinearRecurrence

namespace Nat

section LucasModPair

private lemma modSub_lt {n : ℕ} (hn : 0 < n) (x y : ℕ) : (x + (n - y % n)) % n < n :=
  Nat.mod_lt _ hn

private lemma cast_modSub (n x y : ℕ) [NeZero n] :
    (((x + (n - y % n)) % n : ℕ) : ZMod n) = (x : ZMod n) - (y : ZMod n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt y hn).le,
    ZMod.natCast_self, ZMod.natCast_mod, zero_sub, sub_eq_add_neg]

private lemma cast_emod_toNat (P : ℤ) (n : ℕ) [NeZero n] :
    (((P % (n : ℤ)).toNat : ℕ) : ZMod n) = (P : ZMod n) := by
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg P hn), ZMod.intCast_mod]

private def fastTreeDepth (k : ℕ) : ℕ :=
  if k >>> 256 == 0 then 8
  else if (((k >>> 256) >>> 256) >>> 256) >>> 256 == 0 then 10
  else k

private lemma shiftRight_two_pow_fastTreeDepth (k : ℕ) :
    k >>> (2 ^ fastTreeDepth k) = 0 := by
  unfold fastTreeDepth
  split_ifs with h1 h2
  · exact beq_iff_eq.mp h1
  · rw [← beq_iff_eq]
    simpa [← Nat.shiftRight_add] using h2
  · rw [Nat.shiftRight_eq_div_pow]
    have hk : k < 2 ^ (2 ^ k) :=
      lt_trans k.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) k.lt_two_pow_self)
    exact Nat.div_eq_of_lt hk

private lemma natCasesCps_eq {α : Type*} (x : ℕ) (k : ℕ → α) :
    (Nat.casesOn (motive := fun _ ↦ (ℕ → α) → α) x
      (fun g ↦ g 0) (fun x' g ↦ g (x' + 1))) k = k x := by
  cases x <;> rfl

private def lucasModDoublePair (pMod qMod n a b : ℕ) : ℕ × ℕ :=
  let v := (2 * b + (n - (pMod * a) % n)) % n
  ((a * v) % n, (b * b + (n - (qMod * (a * a)) % n)) % n)

private def lucasModStepBit (pMod qMod n : ℕ) (oddBit : Bool) (a b : ℕ) : ℕ × ℕ :=
  let v := (2 * b + (n - (pMod * a) % n)) % n
  let u0 := (a * v) % n
  let u1 := (b * b + (n - (qMod * (a * a)) % n)) % n
  cond oddBit (u1, (pMod * u1 + (n - (qMod * u0) % n)) % n) (u0, u1)

private def lucasModTree (pMod qMod n k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun rem a b ↦
      let kr := k >>> rem
      cond (kr == 0) (a, b)
        (let v := (2 * b + (n - (pMod * a) % n)) % n
         let u0 := (a * v) % n
         let u1 := (b * b + (n - (qMod * (a * a)) % n)) % n
         cond ((kr &&& 1) != 0) (u1, (pMod * u1 + (n - (qMod * u0) % n)) % n) (u0, u1)))
    (fun d rec rem a b ↦
      cond ((k >>> rem) == 0) (a, b)
        (let p := rec (rem + (1 <<< d)) a b
         (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.1
           (fun g ↦ g 0) (fun a' g ↦ g (a' + 1))) fun a1 ↦
           (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.2
             (fun h ↦ h 0) (fun b' h ↦ h (b' + 1))) fun b1 ↦
             rec rem a1 b1))

/-- Modular $O(\log k)$ binary Lucas pair evaluator returning
`(U_k(P, Q) mod n, U_{k + 1}(P, Q) mod n)` on `ℕ × ℕ` with modular reduction at every step and
$O(\log \log k)$ kernel recursion depth. -/
@[expose] def lucasModPair (P Q : ℤ) (n k : ℕ) : ℕ × ℕ :=
  let pMod := (P % (n : ℤ)).toNat
  let qMod := (Q % (n : ℤ)).toNat
  let depth :=
    if k >>> 256 == 0 then 8
    else if (((k >>> 256) >>> 256) >>> 256) >>> 256 == 0 then 10
    else k
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun rem a b ↦
      let kr := k >>> rem
      cond (kr == 0) (a, b)
        (let v := (2 * b + (n - (pMod * a) % n)) % n
         let u0 := (a * v) % n
         let u1 := (b * b + (n - (qMod * (a * a)) % n)) % n
         cond ((kr &&& 1) != 0) (u1, (pMod * u1 + (n - (qMod * u0) % n)) % n) (u0, u1)))
    (fun d rec rem a b ↦
      cond ((k >>> rem) == 0) (a, b)
        (let p := rec (rem + (1 <<< d)) a b
         (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.1
           (fun g ↦ g 0) (fun a' g ↦ g (a' + 1))) fun a1 ↦
           (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.2
             (fun h ↦ h 0) (fun b' h ↦ h (b' + 1))) fun b1 ↦
             rec rem a1 b1))
    depth 0 0 (1 % n)

private lemma lucasModPair_eq_tree (P Q : ℤ) (n k : ℕ) :
    lucasModPair P Q n k =
      lucasModTree (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n k (fastTreeDepth k) 0 0 (1 % n) :=
  rfl

/-- Base-case evaluation `lucasModPair P Q n 0 = (0, 1 % n)`. -/
theorem lucasModPair_zero (P Q : ℤ) (n : ℕ) :
    lucasModPair P Q n 0 = (0, 1 % n) :=
  rfl

private lemma cast_modSub_lucasV {P Q : ℤ} {n : ℕ} [NeZero n] {m a b : ℕ}
    (h1 : (a : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) m)
    (h2 : (b : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (m + 1)) :
    (((2 * b + (n - ((P % (n : ℤ)).toNat * a) % n)) % n : ℕ) : ZMod n) =
      LinearRecurrence.lucasV (P : ZMod n) (Q : ZMod n) m := by
  rw [cast_modSub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, cast_emod_toNat, h1, h2,
    LinearRecurrence.two_mul_lucasU_succ]
  ring

private lemma cast_lucasModDoublePair {P Q : ℤ} {n : ℕ} [NeZero n] {m a b : ℕ}
    (h1 : (a : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) m)
    (h2 : (b : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (m + 1)) :
    ((lucasModDoublePair (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n a b).1 : ZMod n) =
        LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (2 * m) ∧
      ((lucasModDoublePair (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n a b).2 : ZMod n) =
        LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (2 * m + 1) := by
  have hv := cast_modSub_lucasV h1 h2
  refine ⟨?_, ?_⟩
  · rw [lucasModDoublePair, ZMod.natCast_mod, Nat.cast_mul, h1, hv,
      ← LinearRecurrence.lucasU_two_mul]
  · have hidx : 2 * m + 1 = m + m + 1 := by omega
    rw [lucasModDoublePair, cast_modSub, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      cast_emod_toNat, h1, h2, hidx,
      LinearRecurrence.lucasU_add_one (P : ZMod n) (Q : ZMod n) m m]
    ring

private lemma lucasModStepBit_lt {n : ℕ} (hn : 0 < n) (pMod qMod : ℕ) (oddBit : Bool) (a b : ℕ) :
    (lucasModStepBit pMod qMod n oddBit a b).1 < n ∧
      (lucasModStepBit pMod qMod n oddBit a b).2 < n := by
  cases oddBit <;> simp [lucasModStepBit, Nat.mod_lt _ hn]

private lemma lucasModTree_zero (pMod qMod n k rem a b : ℕ) :
    lucasModTree pMod qMod n k 0 rem a b =
      cond ((k >>> rem) == 0) (a, b)
        (lucasModStepBit pMod qMod n (((k >>> rem) &&& 1) != 0) a b) :=
  rfl

private lemma lucasModTree_succ (pMod qMod n k d rem a b : ℕ) :
    lucasModTree pMod qMod n k (d + 1) rem a b =
      cond ((k >>> rem) == 0) (a, b)
        (let p := lucasModTree pMod qMod n k d (rem + 2 ^ d) a b
         lucasModTree pMod qMod n k d rem p.1 p.2) := by
  have hshl : 1 <<< d = 2 ^ d := by
    rw [Nat.shiftLeft_eq, one_mul]
  change cond ((k >>> rem) == 0) (a, b)
      (let p := lucasModTree pMod qMod n k d (rem + (1 <<< d)) a b
       (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.1
         (fun g ↦ g 0) (fun a' g ↦ g (a' + 1))) fun a1 ↦
         (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.2
           (fun h ↦ h 0) (fun b' h ↦ h (b' + 1))) fun b1 ↦
           lucasModTree pMod qMod n k d rem a1 b1) = _
  rw [natCasesCps_eq, natCasesCps_eq, hshl]

private lemma lucasModTree_lt {n : ℕ} (hn : 0 < n) (pMod qMod k : ℕ) :
    ∀ (d rem a b : ℕ), a < n → b < n →
      (lucasModTree pMod qMod n k d rem a b).1 < n ∧
        (lucasModTree pMod qMod n k d rem a b).2 < n
  | 0, rem, a, b, ha, hb => by
    rw [lucasModTree_zero]
    cases (k >>> rem) == 0
    · exact lucasModStepBit_lt hn pMod qMod _ a b
    · exact ⟨ha, hb⟩
  | d + 1, rem, a, b, ha, hb => by
    rw [lucasModTree_succ]
    cases (k >>> rem) == 0
    · simp only [Bool.cond_false]
      obtain ⟨h1, h2⟩ := lucasModTree_lt hn pMod qMod k d (rem + 2 ^ d) a b ha hb
      exact lucasModTree_lt hn pMod qMod k d rem _ _ h1 h2
    · exact ⟨ha, hb⟩

/-- For `0 < n`, the first coordinate of `lucasModPair P Q n k` is strictly less than `n`. -/
theorem lucasModPair_fst_lt (P Q : ℤ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (lucasModPair P Q n k).1 < n := by
  rw [lucasModPair_eq_tree]
  exact (lucasModTree_lt hn _ _ k _ 0 0 (1 % n) hn (Nat.mod_lt 1 hn)).1

/-- For `0 < n`, the second coordinate of `lucasModPair P Q n k` is strictly less than `n`. -/
theorem lucasModPair_snd_lt (P Q : ℤ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (lucasModPair P Q n k).2 < n := by
  rw [lucasModPair_eq_tree]
  exact (lucasModTree_lt hn _ _ k _ 0 0 (1 % n) hn (Nat.mod_lt 1 hn)).2

private lemma natCast_lucasModTree (P Q : ℤ) (n : ℕ) [NeZero n] (k : ℕ) :
    ∀ (d rem a b : ℕ),
      (a : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (k >>> (rem + 2 ^ d)) →
      (b : ZMod n) =
        LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) ((k >>> (rem + 2 ^ d)) + 1) →
      ((lucasModTree (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n k d rem a b).1 : ZMod n) =
          LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (k >>> rem) ∧
        ((lucasModTree (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n k d rem a b).2 : ZMod n) =
          LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) ((k >>> rem) + 1)
  | 0, rem, a, b, ha, hb => by
    rw [lucasModTree_zero]
    have hshift : k >>> (rem + 2 ^ 0) = (k >>> rem) / 2 := by
      rw [_root_.pow_zero, Nat.shiftRight_add, Nat.shiftRight_one]
    rw [hshift] at ha hb
    by_cases hkr : k >>> rem = 0
    · simp only [hkr, beq_self_eq_true, Bool.cond_true]
      rw [hkr, Nat.zero_div] at ha hb
      exact ⟨ha, hb⟩
    · rw [beq_false_of_ne hkr, Bool.cond_false]
      obtain ⟨hd1, hd2⟩ := cast_lucasModDoublePair ha hb
      have hbit : (((k >>> rem) &&& 1) != 0) = ((k >>> rem) % 2 == 1) := by
        rw [Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one (k >>> rem) with h | h <;> simp [h]
      rw [hbit]
      rcases Nat.mod_two_eq_zero_or_one (k >>> rem) with hmod | hmod
      · have hm_eq : 2 * ((k >>> rem) / 2) = k >>> rem := by omega
        have hbeq : ((k >>> rem) % 2 == 1) = false := by rw [hmod]; rfl
        rw [lucasModStepBit, hbeq, Bool.cond_false]
        exact ⟨by simpa only [lucasModDoublePair, hm_eq] using hd1,
          by simpa only [lucasModDoublePair, hm_eq] using hd2⟩
      · have hm_eq : 2 * ((k >>> rem) / 2) + 1 = k >>> rem := by omega
        have hm_succ : 2 * ((k >>> rem) / 2) + 2 = (k >>> rem) + 1 := by omega
        have hbeq : ((k >>> rem) % 2 == 1) = true := by rw [hmod]; rfl
        rw [lucasModStepBit, hbeq, Bool.cond_true]
        refine ⟨by simpa only [lucasModDoublePair, hm_eq] using hd2, ?_⟩
        change (((((P % (n : ℤ)).toNat *
            (lucasModDoublePair (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n a b).2 +
          (n - ((Q % (n : ℤ)).toNat *
            (lucasModDoublePair (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n a b).1) % n)) % n) :
            ℕ) : ZMod n) = _
        rw [cast_modSub, Nat.cast_mul, Nat.cast_mul, cast_emod_toNat, cast_emod_toNat, hd1, hd2,
          ← LinearRecurrence.lucasU_add_two (P : ZMod n) (Q : ZMod n) (2 * ((k >>> rem) / 2)),
          hm_succ]
  | d + 1, rem, a, b, ha, hb => by
    rw [lucasModTree_succ]
    by_cases hkr : k >>> rem = 0
    · simp only [hkr, beq_self_eq_true, Bool.cond_true]
      have htop : k >>> (rem + 2 ^ (d + 1)) = 0 := by
        rw [Nat.shiftRight_add, hkr, Nat.zero_shiftRight]
      rw [htop] at ha hb
      exact ⟨ha, hb⟩
    · rw [beq_false_of_ne hkr, Bool.cond_false]
      have hpow : rem + 2 ^ d + 2 ^ d = rem + 2 ^ (d + 1) := by
        rw [add_assoc, ← two_mul, _root_.pow_succ']
      rw [← hpow] at ha hb
      obtain ⟨ih1, ih2⟩ := natCast_lucasModTree P Q n k d (rem + 2 ^ d) a b ha hb
      exact natCast_lucasModTree P Q n k d rem _ _ ih1 ih2

/-- Casting `(lucasModPair P Q n k).1` to `ZMod n` yields `U_k(P, Q)` in `ZMod n`. -/
@[simp, grind =]
theorem natCast_lucasModPair_fst (P Q : ℤ) (n : ℕ) [NeZero n] (k : ℕ) :
    ((lucasModPair P Q n k).1 : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) k := by
  rw [lucasModPair_eq_tree]
  have h := (natCast_lucasModTree P Q n k (fastTreeDepth k) 0 0 (1 % n)
    (by simp [shiftRight_two_pow_fastTreeDepth])
    (by simp [shiftRight_two_pow_fastTreeDepth, ZMod.natCast_mod])).1
  simpa using h

/-- Casting `(lucasModPair P Q n k).2` to `ZMod n` yields `U_{k + 1}(P, Q)` in `ZMod n`. -/
@[simp, grind =]
theorem natCast_lucasModPair_snd (P Q : ℤ) (n : ℕ) [NeZero n] (k : ℕ) :
    ((lucasModPair P Q n k).2 : ZMod n) =
      LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (k + 1) := by
  rw [lucasModPair_eq_tree]
  have h := (natCast_lucasModTree P Q n k (fastTreeDepth k) 0 0 (1 % n)
    (by simp [shiftRight_two_pow_fastTreeDepth])
    (by simp [shiftRight_two_pow_fastTreeDepth, ZMod.natCast_mod])).2
  simpa using h

/-- For nonzero `n`, `(lucasModPair P Q n k).1` equals the canonical representative
`(LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) k).val`. -/
theorem lucasModPair_fst_eq_val (P Q : ℤ) (n : ℕ) [NeZero n] (k : ℕ) :
    (lucasModPair P Q n k).1 = (LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) k).val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← natCast_lucasModPair_fst P Q n k, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lucasModPair_fst_lt P Q hn k)]

/-- For nonzero `n`, `(lucasModPair P Q n k).2` equals the canonical representative
`(LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (k + 1)).val`. -/
theorem lucasModPair_snd_eq_val (P Q : ℤ) (n : ℕ) [NeZero n] (k : ℕ) :
    (lucasModPair P Q n k).2 =
      (LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (k + 1)).val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← natCast_lucasModPair_snd P Q n k, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lucasModPair_snd_lt P Q hn k)]

/-- For `0 < n`, `(lucasModPair P Q n k).1 = 0` if and only if
`LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) k = 0`. -/
theorem lucasModPair_fst_eq_zero_iff (P Q : ℤ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (lucasModPair P Q n k).1 = 0 ↔ LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) k = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [lucasModPair_fst_eq_val, ZMod.val_eq_zero]

end LucasModPair

section StrongLucasDefs

/-- **Strong Lucas congruence** for parameters `(P, Q)` and modulus `n`: writing
`n + 1 = d * 2 ^ s` with `d = ordCompl[2] (n + 1)` and `s = (n + 1).factorization 2`, either
`U_d(P, Q) ≡ 0 [ZMOD n]` or `V_{d * 2 ^ r}(P, Q) ≡ 0 [ZMOD n]` for some `r < s`. -/
@[expose] def IsStrongLucasCongruent (P Q : ℤ) (n : ℕ) : Prop :=
  (LinearRecurrence.lucasU P Q (ordCompl[2] (n + 1)) : ZMod n) = 0 ∨
    ∃ r < (n + 1).factorization 2,
      (LinearRecurrence.lucasV P Q (ordCompl[2] (n + 1) * 2 ^ r) : ZMod n) = 0

/-- Definitional characterization of `IsStrongLucasCongruent`. -/
@[grind =]
theorem isStrongLucasCongruent_def (P Q : ℤ) (n : ℕ) :
    IsStrongLucasCongruent P Q n ↔
      (LinearRecurrence.lucasU P Q (ordCompl[2] (n + 1)) : ZMod n) = 0 ∨
        ∃ r < (n + 1).factorization 2,
          (LinearRecurrence.lucasV P Q (ordCompl[2] (n + 1) * 2 ^ r) : ZMod n) = 0 :=
  Iff.rfl

/-- Characterization of `IsStrongLucasCongruent P Q n` via integer divisibility by `(n : ℤ)`. -/
theorem isStrongLucasCongruent_iff_dvd {P Q : ℤ} {n : ℕ} :
    IsStrongLucasCongruent P Q n ↔
      (n : ℤ) ∣ LinearRecurrence.lucasU P Q (ordCompl[2] (n + 1)) ∨
        ∃ r < (n + 1).factorization 2,
          (n : ℤ) ∣ LinearRecurrence.lucasV P Q (ordCompl[2] (n + 1) * 2 ^ r) := by
  rw [isStrongLucasCongruent_def, ← LinearRecurrence.intCast_lucasU,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine or_congr_right (exists_congr fun r ↦ and_congr_right fun _ ↦ ?_)
  rw [← LinearRecurrence.intCast_lucasV, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Strong Lucas probable prime** with parameters `(P, Q)`: an odd integer `n > 1` with
`jacobiSym (P ^ 2 - 4 * Q) n = -1` satisfying `IsStrongLucasCongruent P Q n`. -/
@[expose] def IsStrongLucasProbablePrime (P Q : ℤ) (n : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧ IsStrongLucasCongruent P Q n

/-- Definitional characterization of `IsStrongLucasProbablePrime`. -/
@[grind =]
theorem isStrongLucasProbablePrime_def (P Q : ℤ) (n : ℕ) :
    IsStrongLucasProbablePrime P Q n ↔
      1 < n ∧ Odd n ∧ jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧ IsStrongLucasCongruent P Q n :=
  Iff.rfl

/-- **Strong Lucas pseudoprime** with parameters `(P, Q)`: a composite integer `n` satisfying
`IsStrongLucasProbablePrime P Q n`. -/
@[expose] def IsStrongLucasPseudoprime (P Q : ℤ) (n : ℕ) : Prop :=
  ¬ n.Prime ∧ IsStrongLucasProbablePrime P Q n

/-- Definitional characterization of `IsStrongLucasPseudoprime`. -/
@[grind =]
theorem isStrongLucasPseudoprime_def (P Q : ℤ) (n : ℕ) :
    IsStrongLucasPseudoprime P Q n ↔ ¬ n.Prime ∧ IsStrongLucasProbablePrime P Q n :=
  Iff.rfl

/-- **Standard Lucas probable prime** with parameters `(P, Q)`: an odd integer `n > 1` with
`jacobiSym (P ^ 2 - 4 * Q) n = -1` satisfying
`((LinearRecurrence.lucasU P Q (n + 1) : ℤ) : ZMod n) = 0`. -/
@[expose] def IsLucasProbablePrime (P Q : ℤ) (n : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧
    ((LinearRecurrence.lucasU P Q (n + 1) : ℤ) : ZMod n) = 0

/-- Definitional characterization of `IsLucasProbablePrime`. -/
@[grind =]
theorem isLucasProbablePrime_def (P Q : ℤ) (n : ℕ) :
    IsLucasProbablePrime P Q n ↔
      1 < n ∧ Odd n ∧ jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧
        ((LinearRecurrence.lucasU P Q (n + 1) : ℤ) : ZMod n) = 0 :=
  Iff.rfl

/-- Characterization of `IsLucasProbablePrime P Q n` via integer divisibility by `(n : ℤ)`. -/
theorem isLucasProbablePrime_iff_dvd {P Q : ℤ} {n : ℕ} :
    IsLucasProbablePrime P Q n ↔
      1 < n ∧ Odd n ∧ jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧
        (n : ℤ) ∣ LinearRecurrence.lucasU P Q (n + 1) := by
  rw [isLucasProbablePrime_def, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Standard Lucas pseudoprime** with parameters `(P, Q)`: a composite integer `n` satisfying
`IsLucasProbablePrime P Q n`. -/
@[expose] def IsLucasPseudoprime (P Q : ℤ) (n : ℕ) : Prop :=
  ¬ n.Prime ∧ IsLucasProbablePrime P Q n

/-- Definitional characterization of `IsLucasPseudoprime`. -/
@[grind =]
theorem isLucasPseudoprime_def (P Q : ℤ) (n : ℕ) :
    IsLucasPseudoprime P Q n ↔ ¬ n.Prime ∧ IsLucasProbablePrime P Q n :=
  Iff.rfl

private def splitTwoTree : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ × ℕ)
    (fun k s ↦
      cond ((k &&& 1) == 0)
        ((Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) (k >>> 1)
          (fun g ↦ g 0) (fun k' g ↦ g (k' + 1))) fun k1 ↦ (k1, s + 1))
        (k, s))
    (fun _ rec k s ↦
      cond ((k &&& 1) == 0)
        (let p := rec k s
         (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.1
           (fun g ↦ g 0) (fun k' g ↦ g (k' + 1))) fun k1 ↦
           (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.2
             (fun h ↦ h 0) (fun s' h ↦ h (s' + 1))) fun s1 ↦
             rec k1 s1)
        (k, s))

private def splitTwoFast (m : ℕ) : ℕ × ℕ :=
  splitTwoTree (fastTreeDepth m) m 0

private lemma splitTwoTree_zero (k s : ℕ) :
    splitTwoTree 0 k s = cond ((k &&& 1) == 0) (k >>> 1, s + 1) (k, s) := by
  change cond ((k &&& 1) == 0)
      ((Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) (k >>> 1)
        (fun g ↦ g 0) (fun k' g ↦ g (k' + 1))) fun k1 ↦ (k1, s + 1))
      (k, s) = _
  rw [natCasesCps_eq]

private lemma splitTwoTree_succ (d k s : ℕ) :
    splitTwoTree (d + 1) k s =
      cond ((k &&& 1) == 0)
        (let p := splitTwoTree d k s
         splitTwoTree d p.1 p.2)
        (k, s) := by
  change cond ((k &&& 1) == 0)
      (let p := splitTwoTree d k s
       (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.1
         (fun g ↦ g 0) (fun k' g ↦ g (k' + 1))) fun k1 ↦
         (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.2
           (fun h ↦ h 0) (fun s' h ↦ h (s' + 1))) fun s1 ↦
           splitTwoTree d k1 s1)
      (k, s) = _
  rw [natCasesCps_eq, natCasesCps_eq]

private lemma splitTwoTree_odd (d k s : ℕ) (hodd : k % 2 = 1) :
    splitTwoTree d k s = (k, s) := by
  have hbeq : ((k &&& 1) == 0) = false := by
    rw [Nat.and_one_is_mod, hodd]
    rfl
  cases d with
  | zero => rw [splitTwoTree_zero, hbeq, Bool.cond_false]
  | succ d => rw [splitTwoTree_succ, hbeq, Bool.cond_false]

private lemma splitTwoTree_spec :
    ∀ (d k s : ℕ), k ≠ 0 →
      let p := splitTwoTree d k s
      p.1 ≠ 0 ∧ ordCompl[2] p.1 = ordCompl[2] k ∧
        p.1.factorization 2 + p.2 = k.factorization 2 + s ∧
        (p.1 % 2 = 1 ∨ s + 2 ^ d ≤ p.2)
  | 0, k, s, hk => by
    dsimp only
    rw [splitTwoTree_zero, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · simp only [hmod, beq_self_eq_true, Bool.cond_true, Nat.shiftRight_one]
      have hq_ne : k / 2 ≠ 0 := by omega
      have hmul : 2 * (k / 2) = k := by omega
      have hfac : k.factorization 2 = (k / 2).factorization 2 + 1 := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul (by decide) hq_ne, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, add_comm]
      have hdiv : ordCompl[2] (k / 2) = ordCompl[2] k := by
        have h1 : k / 2 ^ k.factorization 2 =
            (2 * (k / 2)) / (2 * 2 ^ (k / 2).factorization 2) := by
          rw [hmul, hfac, _root_.pow_succ']
        rw [h1, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      exact ⟨hq_ne, hdiv, by omega, Or.inr (by omega)⟩
    · have hbeq : (k % 2 == 0) = false := by rw [hmod]; rfl
      rw [hbeq, Bool.cond_false]
      exact ⟨hk, rfl, rfl, Or.inl hmod⟩
  | d + 1, k, s, hk => by
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · have hbeq : ((k &&& 1) == 0) = true := by rw [Nat.and_one_is_mod, hmod]; rfl
      rw [splitTwoTree_succ, hbeq, Bool.cond_true]
      obtain ⟨hk1, hord1, hfac1, hcase1⟩ := splitTwoTree_spec d k s hk
      obtain ⟨hk2, hord2, hfac2, hcase2⟩ :=
        splitTwoTree_spec d (splitTwoTree d k s).1 (splitTwoTree d k s).2 hk1
      refine ⟨hk2, hord2.trans hord1, hfac2.trans hfac1, ?_⟩
      rcases hcase2 with hodd2 | hle2
      · exact Or.inl hodd2
      · rcases hcase1 with hodd1 | hle1
        · rw [splitTwoTree_odd d _ _ hodd1]
          exact Or.inl hodd1
        · refine Or.inr ?_
          dsimp only
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [_root_.pow_succ', two_mul]
          omega
    · rw [splitTwoTree_odd (d + 1) k s hmod]
      exact ⟨hk, rfl, rfl, Or.inl hmod⟩

private lemma splitTwoFast_eq {m : ℕ} (hm : m ≠ 0) :
    splitTwoFast m = (ordCompl[2] m, m.factorization 2) := by
  obtain ⟨hp_ne, hord, hfac, hcase⟩ := splitTwoTree_spec (fastTreeDepth m) m 0 hm
  rw [← splitTwoFast] at hp_ne hord hfac hcase
  rcases hcase with hodd | hle
  · have hndvd : ¬ 2 ∣ (splitTwoFast m).1 := by omega
    have hpfac : (splitTwoFast m).1.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    have hpord : (splitTwoFast m).1 = ordCompl[2] m := by
      simpa [hpfac] using hord
    exact Prod.ext hpord (by omega)
  · exfalso
    have hsh := shiftRight_two_pow_fastTreeDepth m
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hsh
    have hlt : m < 2 ^ (2 ^ fastTreeDepth m) :=
      hsh.resolve_left (Nat.pow_pos (by decide : 0 < 2)).ne'
    have hfac_ge : 2 ^ fastTreeDepth m ≤ m.factorization 2 := by omega
    have hpow_le : 2 ^ (2 ^ fastTreeDepth m) ≤ m :=
      le_trans (Nat.pow_le_pow_right (by decide) hfac_ge)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m 2))
    omega

private lemma modSub_eq_zero_iff_cast_eq_zero {n : ℕ} [NeZero n] (x y : ℕ) :
    (x + (n - y % n)) % n = 0 ↔ (((x + (n - y % n)) % n : ℕ) : ZMod n) = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (modSub_lt hn x y)]

private def checkLucasVLoop (pMod qMod n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun _ _ ↦ false)
    (fun _ loop a b ↦
      let v := (2 * b + (n - (pMod * a) % n)) % n
      cond (v == 0) true
        (let u0 := (a * v) % n
         let u1 := (b * b + (n - (qMod * (a * a)) % n)) % n
         (Nat.casesOn (motive := fun _ ↦ (ℕ → Bool) → Bool) u0
           (fun g ↦ g 0) (fun a' g ↦ g (a' + 1))) fun a1 ↦
           (Nat.casesOn (motive := fun _ ↦ (ℕ → Bool) → Bool) u1
             (fun h ↦ h 0) (fun b' h ↦ h (b' + 1))) fun b1 ↦
             loop a1 b1))

private lemma checkLucasVLoop_step (pMod qMod n s a b : ℕ) :
    checkLucasVLoop pMod qMod n (s + 1) a b =
      (((2 * b + (n - (pMod * a) % n)) % n == 0) ||
        let d := lucasModDoublePair pMod qMod n a b
        checkLucasVLoop pMod qMod n s d.1 d.2) := by
  change cond (((2 * b + (n - (pMod * a) % n)) % n) == 0) true
      ((Nat.casesOn (motive := fun _ ↦ (ℕ → Bool) → Bool)
          ((a * ((2 * b + (n - (pMod * a) % n)) % n)) % n)
          (fun g ↦ g 0) (fun a' g ↦ g (a' + 1))) fun a1 ↦
        (Nat.casesOn (motive := fun _ ↦ (ℕ → Bool) → Bool)
            ((b * b + (n - (qMod * (a * a)) % n)) % n)
            (fun h ↦ h 0) (fun b' h ↦ h (b' + 1))) fun b1 ↦
          checkLucasVLoop pMod qMod n s a1 b1) = _
  rw [natCasesCps_eq, natCasesCps_eq]
  cases ((2 * b + (n - (pMod * a) % n)) % n) == 0 <;> rfl

private lemma checkLucasVLoop_eq_true_iff {P Q : ℤ} {n : ℕ} [NeZero n] (s : ℕ) :
    ∀ (m a b : ℕ),
      (a : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) m →
      (b : ZMod n) = LinearRecurrence.lucasU (P : ZMod n) (Q : ZMod n) (m + 1) →
      (checkLucasVLoop (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n s a b = true ↔
        ∃ r < s,
          LinearRecurrence.lucasV (P : ZMod n) (Q : ZMod n) (m * 2 ^ r) = 0) := by
  induction s with
  | zero =>
    intro m a b _ _
    simp [checkLucasVLoop]
  | succ s ih =>
    intro m a b h1 h2
    obtain ⟨hd1, hd2⟩ := cast_lucasModDoublePair h1 h2
    have hstep := ih (2 * m) _ _ hd1 hd2
    rw [checkLucasVLoop_step]
    simp only [Bool.or_eq_true, beq_iff_eq, modSub_eq_zero_iff_cast_eq_zero,
      cast_modSub_lucasV h1 h2, hstep]
    constructor
    · rintro (h0 | ⟨r, hr, hVr⟩)
      · exact ⟨0, Nat.succ_pos s, by simpa using h0⟩
      · refine ⟨r + 1, Nat.succ_lt_succ hr, ?_⟩
        have hidx : m * 2 ^ (r + 1) = 2 * m * 2 ^ r := by ring
        rwa [hidx]
    · rintro ⟨r, hr, hVr⟩
      rcases r with _ | r
      · exact Or.inl (by simpa using hVr)
      · refine Or.inr ⟨r, Nat.lt_of_succ_lt_succ hr, ?_⟩
        have hidx : 2 * m * 2 ^ r = m * 2 ^ (r + 1) := by ring
        rwa [hidx]

/-- Kernel-fast Boolean checker for `IsStrongLucasCongruent P Q n` avoiding `Nat.factorization`
and reducing modulo `n` on `ℕ × ℕ` at every binary step in $O(\log \log n)$ kernel stack depth. -/
@[expose] def decideStrongLucasCongruent (P Q : ℤ) (n : ℕ) : Bool :=
  let m := n + 1
  let depth :=
    if m >>> 256 == 0 then 8
    else if (((m >>> 256) >>> 256) >>> 256) >>> 256 == 0 then 10
    else m
  let pMod := (P % (n : ℤ)).toNat
  let qMod := (Q % (n : ℤ)).toNat
  match Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ × ℕ)
      (fun k s ↦
        cond ((k &&& 1) == 0)
          ((Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) (k >>> 1)
            (fun g ↦ g 0) (fun k' g ↦ g (k' + 1))) fun k1 ↦ (k1, s + 1))
          (k, s))
      (fun _ rec k s ↦
        cond ((k &&& 1) == 0)
          (let p := rec k s
           (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.1
             (fun g ↦ g 0) (fun k' g ↦ g (k' + 1))) fun k1 ↦
             (Nat.casesOn (motive := fun _ ↦ (ℕ → ℕ × ℕ) → ℕ × ℕ) p.2
               (fun h ↦ h 0) (fun s' h ↦ h (s' + 1))) fun s1 ↦
               rec k1 s1)
          (k, s))
      depth m 0 with
  | (d, s) =>
    match lucasModPair P Q n d with
    | (u_d, u_d1) =>
      cond (u_d == 0) true
        (Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun _ _ ↦ false)
          (fun _ loop a b ↦
            let v := (2 * b + (n - (pMod * a) % n)) % n
            cond (v == 0) true
              (let u0 := (a * v) % n
               let u1 := (b * b + (n - (qMod * (a * a)) % n)) % n
               (Nat.casesOn (motive := fun _ ↦ (ℕ → Bool) → Bool) u0
                 (fun g ↦ g 0) (fun a' g ↦ g (a' + 1))) fun a1 ↦
                 (Nat.casesOn (motive := fun _ ↦ (ℕ → Bool) → Bool) u1
                   (fun h ↦ h 0) (fun b' h ↦ h (b' + 1))) fun b1 ↦
                   loop a1 b1))
          s u_d u_d1)

private lemma decideStrongLucasCongruent_eq_aux (P Q : ℤ) (n : ℕ) :
    decideStrongLucasCongruent P Q n =
      match splitTwoFast (n + 1) with
      | (d, s) =>
        ((lucasModPair P Q n d).1 == 0) ||
          checkLucasVLoop (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n s
            (lucasModPair P Q n d).1 (lucasModPair P Q n d).2 := by
  have hdef : decideStrongLucasCongruent P Q n =
      match splitTwoFast (n + 1) with
      | (d, s) =>
        match lucasModPair P Q n d with
        | (u_d, u_d1) =>
          cond (u_d == 0) true
            (checkLucasVLoop (P % (n : ℤ)).toNat (Q % (n : ℤ)).toNat n s u_d u_d1) :=
    rfl
  rw [hdef]
  rcases splitTwoFast (n + 1) with ⟨d, s⟩
  dsimp only
  rcases lucasModPair P Q n d with ⟨u_d, u_d1⟩
  dsimp only
  cases u_d == 0 <;> rfl

/-- For `0 < n`, `decideStrongLucasCongruent P Q n` returns `true` if and only if
`IsStrongLucasCongruent P Q n` holds. -/
@[simp, grind =]
theorem decideStrongLucasCongruent_eq_true_iff {P Q : ℤ} {n : ℕ} (hn : 0 < n) :
    decideStrongLucasCongruent P Q n = true ↔ IsStrongLucasCongruent P Q n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [decideStrongLucasCongruent_eq_aux, splitTwoFast_eq (Nat.succ_ne_zero n)]
  dsimp only
  rw [Bool.or_eq_true, beq_iff_eq, lucasModPair_fst_eq_zero_iff P Q hn,
    checkLucasVLoop_eq_true_iff _ _ _ _
      (natCast_lucasModPair_fst P Q n _) (natCast_lucasModPair_snd P Q n _),
    isStrongLucasCongruent_def]

/-- For `0 < n`, `decideStrongLucasCongruent P Q n` returns `false` if and only if
`¬ IsStrongLucasCongruent P Q n`. -/
theorem decideStrongLucasCongruent_eq_false_iff {P Q : ℤ} {n : ℕ} (hn : 0 < n) :
    decideStrongLucasCongruent P Q n = false ↔ ¬ IsStrongLucasCongruent P Q n := by
  rw [← Bool.not_eq_true, decideStrongLucasCongruent_eq_true_iff hn]

/-- Every strong Lucas congruence `IsStrongLucasCongruent P Q n` implies the standard Lucas
congruence `(LinearRecurrence.lucasU P Q (n + 1) : ZMod n) = 0`. -/
theorem IsStrongLucasCongruent.lucasU_add_one_eq_zero {P Q : ℤ} {n : ℕ}
    (h : IsStrongLucasCongruent P Q n) :
    (LinearRecurrence.lucasU P Q (n + 1) : ZMod n) = 0 := by
  have hsplit : ordCompl[2] (n + 1) * 2 ^ ((n + 1).factorization 2) = n + 1 :=
    Nat.div_mul_cancel (Nat.ordProj_dvd (n + 1) 2)
  rw [← hsplit, LinearRecurrence.lucasU_mul_two_pow]
  rcases h with hU | ⟨r, hr, hVr⟩
  · rw [hU, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hr) hVr, mul_zero]

/-- Every strong Lucas probable prime is a standard Lucas probable prime with the same parameters
`(P, Q)`. -/
theorem IsStrongLucasProbablePrime.isLucasProbablePrime {P Q : ℤ} {n : ℕ}
    (h : IsStrongLucasProbablePrime P Q n) : IsLucasProbablePrime P Q n := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [LinearRecurrence.intCast_lucasU]
  exact h.2.2.2.lucasU_add_one_eq_zero

/-- Every strong Lucas pseudoprime is a standard Lucas pseudoprime with the same parameters
`(P, Q)`. -/
theorem IsStrongLucasPseudoprime.isLucasPseudoprime {P Q : ℤ} {n : ℕ}
    (h : IsStrongLucasPseudoprime P Q n) : IsLucasPseudoprime P Q n :=
  ⟨h.1, h.2.isLucasProbablePrime⟩

/-- **Automatic coprimality for standard Lucas probable primes.** Every standard Lucas probable
prime `n` with parameters `(P, Q)` is coprime to `2 * Q * (P ^ 2 - 4 * Q)` in `ℤ`. -/
theorem IsLucasProbablePrime.isCoprime_two_mul_Q_mul_disc {P Q : ℤ} {n : ℕ}
    (h : IsLucasProbablePrime P Q n) :
    IsCoprime (n : ℤ) (2 * Q * (P ^ 2 - 4 * Q)) := by
  obtain ⟨hn1, hodd, hjac, hU⟩ := h
  have hcop2 : IsCoprime (n : ℤ) 2 := by
    rcases hodd with ⟨k, rfl⟩
    exact ⟨1, -(k : ℤ), by push_cast; ring⟩
  have hcopD : IsCoprime (n : ℤ) (P ^ 2 - 4 * Q) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    by_contra hgcd
    have h0 : jacobiSym (P ^ 2 - 4 * Q) n = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd⟩
    omega
  have hcopQ : IsCoprime (n : ℤ) Q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    let p : ℕ := ((n : ℤ).gcd Q).minFac
    have hp : p.Prime := Nat.minFac_prime hgcd
    have : Fact p.Prime := ⟨hp⟩
    have hpg : (p : ℤ) ∣ ((n : ℤ).gcd Q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
    have hpn : (p : ℤ) ∣ (n : ℤ) := hpg.trans (Int.gcd_dvd_left (n : ℤ) Q)
    have hpQ : (p : ℤ) ∣ Q := hpg.trans (Int.gcd_dvd_right (n : ℤ) Q)
    have hQz : (Q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mpr hpQ
    have hU_dvd : (p : ℤ) ∣ LinearRecurrence.lucasU P Q (n + 1) :=
      hpn.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hU)
    have hUz : ((LinearRecurrence.lucasU P Q (n + 1) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hU_dvd
    have hpow : LinearRecurrence.lucasU (P : ZMod p) 0 (n + 1) = (P : ZMod p) ^ n := by
      have hsol : (LinearRecurrence.orderTwo ((P : ZMod p) + 0) ((P : ZMod p) * 0)).IsSolution
          (LinearRecurrence.lucasU (P : ZMod p) 0) := by
        simpa only [add_zero, mul_zero] using
          LinearRecurrence.isSolution_orderTwo_lucasU (P : ZMod p) 0
      simpa using LinearRecurrence.sub_mul_eq_pow_mul_of_isSolution_orderTwo hsol n
    rw [LinearRecurrence.intCast_lucasU, hQz, hpow] at hUz
    have hPz : (P : ZMod p) = 0 := by
      by_contra hPne
      exact pow_ne_zero n hPne hUz
    have hDz : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hPz, hQz]
      ring
    have hpD : (p : ℤ) ∣ P ^ 2 - 4 * Q :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hDz
    have hunit : IsUnit (p : ℤ) := hcopD.isUnit_of_dvd' hpn hpD
    have hp_le : p ≤ 1 := by
      rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> omega
    exact absurd hp_le (not_le.mpr hp.one_lt)
  exact (hcop2.mul_right hcopQ).mul_right hcopD

/-- Every standard Lucas probable prime `n` with parameters `(P, Q)` satisfies
`(n : ℤ).gcd (2 * Q * (P ^ 2 - 4 * Q)) = 1`. -/
theorem IsLucasProbablePrime.gcd_two_mul_Q_mul_disc_eq_one {P Q : ℤ} {n : ℕ}
    (h : IsLucasProbablePrime P Q n) :
    (n : ℤ).gcd (2 * Q * (P ^ 2 - 4 * Q)) = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp h.isCoprime_two_mul_Q_mul_disc

/-- **Automatic coprimality for strong Lucas probable primes.** Every strong Lucas probable prime
`n` with parameters `(P, Q)` is coprime to `2 * Q * (P ^ 2 - 4 * Q)` in `ℤ`. -/
theorem IsStrongLucasProbablePrime.isCoprime_two_mul_Q_mul_disc {P Q : ℤ} {n : ℕ}
    (h : IsStrongLucasProbablePrime P Q n) :
    IsCoprime (n : ℤ) (2 * Q * (P ^ 2 - 4 * Q)) :=
  h.isLucasProbablePrime.isCoprime_two_mul_Q_mul_disc

/-- Every strong Lucas probable prime `n` with parameters `(P, Q)` satisfies
`(n : ℤ).gcd (2 * Q * (P ^ 2 - 4 * Q)) = 1`. -/
theorem IsStrongLucasProbablePrime.gcd_two_mul_Q_mul_disc_eq_one {P Q : ℤ} {n : ℕ}
    (h : IsStrongLucasProbablePrime P Q n) :
    (n : ℤ).gcd (2 * Q * (P ^ 2 - 4 * Q)) = 1 :=
  h.isLucasProbablePrime.gcd_two_mul_Q_mul_disc_eq_one

end StrongLucasDefs

section PrimeSoundnessAndWitnesses

/-- **Lucas congruence at odd primes with Jacobi symbol `-1`.** For any odd prime `p` and
integers `P, Q` with `jacobiSym (P ^ 2 - 4 * Q) p = -1`,
`(LinearRecurrence.lucasU P Q (p + 1) : ZMod p) = 0`. -/
theorem Prime.lucasU_add_one_eq_zero_of_jacobiSym_eq_neg_one {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {P Q : ℤ} (hjac : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    (LinearRecurrence.lucasU P Q (p + 1) : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd even_two (Nat.not_even_iff_odd.mpr hodd)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  let d : ZMod p := ((P ^ 2 - 4 * Q : ℤ) : ZMod p)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have : CharP (QuadraticAlgebra (ZMod p) d 0) p :=
    ⟨fun n ↦ by simp [QuadraticAlgebra.ext_iff, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  have hd_pow : d ^ (p / 2) = -1 := by
    rw [← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym, hjac, Int.cast_neg,
      Int.cast_one]
  let ε : QuadraticAlgebra (ZMod p) d 0 := QuadraticAlgebra.omega
  have hε_sq : ε ^ 2 = algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) d := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hε_pow : ε ^ p = -ε := by
    have hp_eq : 2 * (p / 2) + 1 = p := Nat.two_mul_div_two_add_one_of_odd hodd
    calc
      ε ^ p = ε ^ (2 * (p / 2) + 1) := by rw [hp_eq]
      _ = (ε ^ 2) ^ (p / 2) * ε := by rw [pow_add, pow_mul, pow_one]
      _ = algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) (d ^ (p / 2)) * ε := by
          rw [hε_sq, map_pow]
      _ = -ε := by rw [hd_pow, map_neg, map_one, neg_one_mul]
  let α : QuadraticAlgebra (ZMod p) d 0 := ⟨inv2 * (P : ZMod p), inv2⟩
  let β : QuadraticAlgebra (ZMod p) d 0 := ⟨inv2 * (P : ZMod p), -inv2⟩
  have hα_decomp : α =
      algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) (inv2 * (P : ZMod p)) +
        algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) inv2 * ε := by
    ext <;> simp [α, ε]
  have hβ_decomp : β =
      algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) (inv2 * (P : ZMod p)) -
        algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) inv2 * ε := by
    ext <;> simp [β, ε]
  have hβ_star : star α = β := by
    ext <;> simp [α, β]
  have hsum : α + β = algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) (P : ZMod p) := by
    ext
    · change inv2 * (P : ZMod p) + inv2 * (P : ZMod p) = (P : ZMod p)
      rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    · exact add_neg_cancel inv2
  have hprod : α * β = algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0) (Q : ZMod p) := by
    ext
    · change inv2 * (P : ZMod p) * (inv2 * (P : ZMod p)) + d * inv2 * -inv2 = (Q : ZMod p)
      have h4 : (2 * inv2) ^ 2 = 1 := by rw [mul_inv_cancel₀ h2, one_pow]
      have hd_eq : d = (P : ZMod p) ^ 2 - 4 * (Q : ZMod p) := by
        simp [d]
      calc
        inv2 * (P : ZMod p) * (inv2 * (P : ZMod p)) + d * inv2 * -inv2
          = (2 * inv2) ^ 2 * (Q : ZMod p) := by rw [hd_eq]; ring
        _ = (Q : ZMod p) := by rw [h4, one_mul]
    · change inv2 * (P : ZMod p) * -inv2 + inv2 * (inv2 * (P : ZMod p)) + 0 * inv2 * -inv2 = 0
      ring
  have hdiff : α - β = ε := by
    ext
    · exact sub_self _
    · change inv2 - -inv2 = 1
      rw [sub_neg_eq_add, ← two_mul, mul_inv_cancel₀ h2]
  have hα_pow : α ^ p = β := by
    calc
      α ^ p = (algebraMap (ZMod p) _ (inv2 * (P : ZMod p))) ^ p +
          (algebraMap (ZMod p) _ inv2 * ε) ^ p := by
          rw [hα_decomp, add_pow_char]
      _ = algebraMap (ZMod p) _ ((inv2 * (P : ZMod p)) ^ p) +
          algebraMap (ZMod p) _ (inv2 ^ p) * ε ^ p := by rw [mul_pow, ← map_pow, ← map_pow]
      _ = β := by rw [ZMod.pow_card, ZMod.pow_card, hε_pow, hβ_decomp, mul_neg, sub_eq_add_neg]
  have hβ_pow : β ^ p = α := by
    calc
      β ^ p = star (α ^ p) := by rw [← hβ_star, star_pow]
      _ = star β := by rw [hα_pow]
      _ = α := by rw [← hβ_star, star_star]
  have hpow_succ : α ^ (p + 1) - β ^ (p + 1) = 0 := by
    rw [pow_succ, pow_succ, hα_pow, hβ_pow, mul_comm β α, sub_self]
  have hbinet := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β (p + 1)
  rw [hdiff, hsum, hprod,
    ← LinearRecurrence.map_lucasU (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) d 0)),
    hpow_succ] at hbinet
  have him := congrArg QuadraticAlgebra.im hbinet
  simpa [ε, -LinearRecurrence.map_lucasU] using him

/-- **Prime soundness of the strong Lucas probable prime test.** Every odd prime `p` with
`jacobiSym (P ^ 2 - 4 * Q) p = -1` satisfies `IsStrongLucasProbablePrime P Q p`. -/
theorem Prime.isStrongLucasProbablePrime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {P Q : ℤ} (hjac : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    IsStrongLucasProbablePrime P Q p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp.one_lt, hodd, hjac, ?_⟩
  have hU := hp.lucasU_add_one_eq_zero_of_jacobiSym_eq_neg_one hodd hjac
  have hsplit : ordCompl[2] (p + 1) * 2 ^ ((p + 1).factorization 2) = p + 1 :=
    Nat.div_mul_cancel (Nat.ordProj_dvd (p + 1) 2)
  rw [← hsplit, LinearRecurrence.lucasU_mul_two_pow, _root_.mul_eq_zero] at hU
  rw [isStrongLucasCongruent_def]
  rcases hU with hUd | hprod
  · exact Or.inl hUd
  · obtain ⟨r, hr, hVr⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact Or.inr ⟨r, Finset.mem_range.mp hr, hVr⟩

private lemma intCast_lucasV_zmod_eq_zero_iff (P Q : ℤ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((LinearRecurrence.lucasV P Q k : ℤ) : ZMod n) = 0 ↔
      (2 * (lucasModPair P Q n k).2 +
        (n - ((P % (n : ℤ)).toNat * (lucasModPair P Q n k).1) % n)) % n = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [modSub_eq_zero_iff_cast_eq_zero,
    cast_modSub_lucasV (natCast_lucasModPair_fst P Q n k) (natCast_lucasModPair_snd P Q n k),
    LinearRecurrence.intCast_lucasV]

/-- $323 = 17 \times 19$ is a standard Lucas pseudoprime for $(P, Q) = (1, -1)$ ($D = 5$) that is
neither a strong Lucas probable prime nor a strong Lucas pseudoprime for $(1, -1)$. -/
theorem lucasU_323_dvd_and_not_isStrongLucasPseudoprime :
    IsLucasPseudoprime 1 (-1) 323 ∧
      ¬ IsStrongLucasProbablePrime 1 (-1) 323 ∧
      ¬ IsStrongLucasPseudoprime 1 (-1) 323 := by
  have hcomp : ¬ (323).Prime := fun hp ↦
    absurd (hp.eq_one_or_self_of_dvd 17 (by decide)) (by decide)
  have hjac : jacobiSym ((1 : ℤ) ^ 2 - 4 * (-1)) 323 = -1 := by norm_num
  have hU : ((LinearRecurrence.lucasU 1 (-1) 324 : ℤ) : ZMod 323) = 0 := by
    rw [LinearRecurrence.intCast_lucasU, ← lucasModPair_fst_eq_zero_iff 1 (-1) (by decide) 324]
    decide
  have hnot_prp : ¬ IsStrongLucasProbablePrime 1 (-1) 323 := fun h ↦ by
    have hcong : decideStrongLucasCongruent 1 (-1) 323 = true :=
      (decideStrongLucasCongruent_eq_true_iff (by decide)).mpr h.2.2.2
    exact absurd hcong (by decide)
  exact ⟨⟨hcomp, by decide, ⟨161, rfl⟩, hjac, hU⟩, hnot_prp, fun h ↦ hnot_prp h.2⟩

/-- $5459 = 53 \times 103$ ($5460 = 1365 \cdot 2^2$) is a strong Lucas pseudoprime for
$(P, Q) = (1, 2)$ ($D = -7$) via $V_{2730}(1, 2) \equiv 0 \pmod{5459}$, while
$U_{1365}(1, 2) \not\equiv 0 \pmod{5459}$ and $V_{1365}(1, 2) \not\equiv 0 \pmod{5459}$. -/
theorem isStrongLucasPseudoprime_5459 :
    IsStrongLucasPseudoprime 1 2 5459 ∧
      ((LinearRecurrence.lucasU 1 2 (ordCompl[2] 5460) : ℤ) : ZMod 5459) ≠ 0 ∧
      ((LinearRecurrence.lucasV 1 2 1365 : ℤ) : ZMod 5459) ≠ 0 ∧
      ((LinearRecurrence.lucasV 1 2 2730 : ℤ) : ZMod 5459) = 0 := by
  have hcomp : ¬ (5459).Prime := fun hp ↦
    absurd (hp.eq_one_or_self_of_dvd 53 (by decide)) (by decide)
  have hjac : jacobiSym ((1 : ℤ) ^ 2 - 4 * 2) 5459 = -1 := by norm_num
  have hcong : IsStrongLucasCongruent 1 2 5459 :=
    (decideStrongLucasCongruent_eq_true_iff (by decide)).mp (by decide)
  have hd : ordCompl[2] 5460 = 1365 :=
    (congrArg Prod.fst (splitTwoFast_eq (by decide : 5460 ≠ 0))).symm.trans (by decide)
  refine ⟨⟨hcomp, by decide, ⟨2729, rfl⟩, hjac, hcong⟩, ?_, ?_, ?_⟩
  · rw [hd, LinearRecurrence.intCast_lucasU, ne_eq,
      ← lucasModPair_fst_eq_zero_iff 1 2 (by decide) 1365]
    decide
  · rw [ne_eq, intCast_lucasV_zmod_eq_zero_iff 1 2 (by decide) 1365]
    decide
  · rw [intCast_lucasV_zmod_eq_zero_iff 1 2 (by decide) 2730]
    decide

/-- $5777 = 53 \times 109$ ($5778 = 2889 \cdot 2^1$) is a strong Lucas pseudoprime for
$(P, Q) = (1, -1)$ ($D = 5$) via $U_{2889}(1, -1) \equiv 0 \pmod{5777}$, while
$V_{2889}(1, -1) \not\equiv 0 \pmod{5777}$. -/
theorem isStrongLucasPseudoprime_5777 :
    IsStrongLucasPseudoprime 1 (-1) 5777 ∧
      ((LinearRecurrence.lucasU 1 (-1) (ordCompl[2] 5778) : ℤ) : ZMod 5777) = 0 ∧
      ((LinearRecurrence.lucasV 1 (-1) 2889 : ℤ) : ZMod 5777) ≠ 0 := by
  have hcomp : ¬ (5777).Prime := fun hp ↦
    absurd (hp.eq_one_or_self_of_dvd 53 (by decide)) (by decide)
  have hjac : jacobiSym ((1 : ℤ) ^ 2 - 4 * (-1)) 5777 = -1 := by norm_num
  have hcong : IsStrongLucasCongruent 1 (-1) 5777 :=
    (decideStrongLucasCongruent_eq_true_iff (by decide)).mp (by decide)
  have hd : ordCompl[2] 5778 = 2889 :=
    (congrArg Prod.fst (splitTwoFast_eq (by decide : 5778 ≠ 0))).symm.trans (by decide)
  refine ⟨⟨hcomp, by decide, ⟨2888, rfl⟩, hjac, hcong⟩, ?_, ?_⟩
  · rw [hd, LinearRecurrence.intCast_lucasU,
      ← lucasModPair_fst_eq_zero_iff 1 (-1) (by decide) 2889]
    decide
  · rw [ne_eq, intCast_lucasV_zmod_eq_zero_iff 1 (-1) (by decide) 2889]
    decide

end PrimeSoundnessAndWitnesses

end Nat
