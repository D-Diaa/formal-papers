module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Hudson's Modified Real Characters, Consecutive Sign Triples, and Correlation Identities

This module constructs all thirteen prime-modified real characters from R. H. Hudson's 1974 study
of completely multiplicative `±1`-valued arithmetic functions avoiding four consecutive equal
values, proves the unconditional converse theorem over any `[CommRing R]` with `[NeZero (2 : R)]`,
establishes strict branch mutual exclusivity and pairwise distinctness of all thirteen profiles,
and develops A. Hildebrand's 1987 four-point run-indicator correlation expansion.

## Main declarations

* `primeFactorProd`, `hudsonOddPrimes`, `hudsonOddPrime`, `hudsonModFour`, `hudsonDyadic`,
  `eq_hudsonOddPrime_of_prime_vals`, `eq_hudsonModFour_of_prime_vals`,
  `eq_hudsonDyadic_of_prime_vals`, `hudsonOddPrime_pow_mul_of_not_dvd`,
  `hudsonModFour_pow_mul_of_not_two_dvd`, `hudsonDyadic_pow_mul_of_not_two_dvd`.
* `exists_triple_hudsonOddPrime`, `exists_triple_hudsonModFour`, `exists_triple_hudsonDyadic`,
  `not_exists_quadruple_hudsonOddPrime`, `not_exists_quadruple_hudsonModFour`,
  `not_exists_quadruple_hudsonDyadic`, `length_three_of_hudson_profile`.
* `hudson_branches_mutually_exclusive`, `hudsonThirteen`, `hudsonThirteen_injective`.
* `corrSum4`, `prod_one_add_Icc_four_eq_sum_corrSum4`,
  `forall_eq_one_four_iff_prod_sixteen`, `not_forall_eq_one_four_iff_prod_zero`,
  `HudsonProfileSpec`, `hudsonFivePlusSpec`, `hudsonSevenMinusSpec`, `hudsonFourPlusSpec`.

## References

* R. H. Hudson, *On sequences containing at most 3 pairwise consecutive elements in the same
  class*, J. Reine Angew. Math. **268/269** (1974), 320–327.
* A. Hildebrand, *Multiplicative functions at consecutive integers*, Pacific J. Math. **129**
  (1987), 307–319.

## Source correspondence

* Companion exposition (`\label{sec:hcp-main}`): `\label{def:hcp-prime-prod}`,
  `\label{prop:hcp-prime-prod-props}`,
  `\label{def:hcp-three-families}`, `\label{thm:hcp-family-evaluation}`, `\label{prop:hcp-triples}`,
  `\label{thm:hcp-quadruple-omission}`, `\label{thm:hcp-converse}`, `\label{thm:hcp-exclusivity}`,
  `\label{thm:hcp-thirteen-injective}`, `\label{def:hcp-corr-sum}`,
  `\label{thm:hcp-hildebrand-indicator}`, `\label{def:hcp-profile-spec}`,
  `\label{prop:hcp-profile-spec-valid}`.
-/

@[expose] public section

namespace NumberTheory.ArithmeticFunction.HudsonCharacterProfiles

/-! ### 1. Sign algebra and prime-factorization completely multiplicative template -/

section SignAndTemplate
/-- In any ring `R` with `NeZero (2 : R)`, `-1` and `1` are distinct. -/
theorem neg_one_ne_one_of_neZero_two {R : Type*} [Ring R] [NeZero (2 : R)] : (-1 : R) ≠ 1 := by
  intro h
  have h2 : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = (-1) + 1 := congrArg (· + 1) h.symm
      _ = 0 := neg_add_cancel 1
  exact NeZero.ne (2 : R) h2
/-- In any ring `R` with `NeZero (2 : R)`, `1` and `-1` are distinct. -/
theorem one_ne_neg_one_of_neZero_two {R : Type*} [Ring R] [NeZero (2 : R)] : (1 : R) ≠ -1 :=
  neg_one_ne_one_of_neZero_two.symm
/-- If `x : R` satisfies `x = 1 ∨ x = -1` and `x ≠ 1`, then `x = -1`. -/
theorem eq_neg_one_of_pm_one_of_ne_one {R : Type*} [Ring R] {x : R}
    (hx : x = 1 ∨ x = -1) (hne : x ≠ 1) : x = -1 := by
  rcases hx with rfl | rfl
  · exact False.elim (hne rfl)
  · rfl
/-- The two-element sign set `{1, -1}` in any ring `R` is closed under multiplication. -/
theorem pm_one_mul {R : Type*} [Ring R] {x y : R}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul (-1))
  · rcases hy with rfl | rfl
    · exact Or.inr (mul_one (-1))
    · left
      rw [neg_mul_neg, mul_one]
/-- Natural powers of elements in `{1, -1}` remain in `{1, -1}`. -/
theorem pm_one_pow {R : Type*} [Ring R] {x : R} (hx : x = 1 ∨ x = -1) (k : ℕ) :
    x ^ k = 1 ∨ x ^ k = -1 := by
  induction k with
  | zero => exact Or.inl (pow_zero x)
  | succ k ih =>
    rw [pow_succ]
    exact pm_one_mul ih hx
/-- Finite products of elements in `{1, -1}` over a commutative ring remain in `{1, -1}`. -/
theorem pm_one_prod {ι R : Type*} [CommRing R] (s : Finset ι) (g : ι → R)
    (hg : ∀ i ∈ s, g i = 1 ∨ g i = -1) : (∏ i ∈ s, g i) = 1 ∨ (∏ i ∈ s, g i) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl Finset.prod_empty
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    refine pm_one_mul (hg a (Finset.mem_insert_self a s)) ?_
    exact ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
/-- Canonical completely multiplicative arithmetic function extending `w : ℕ → R` by `0` at `0`
and `∏ p ∈ n.primeFactors, w p ^ n.factorization p` on `n ≥ 1`. -/
def primeFactorProd {R : Type*} [CommRing R] (w : ℕ → R) : ArithmeticFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else ∏ p ∈ n.primeFactors, w p ^ n.factorization p, ite_eq_left rfl⟩
/-- `primeFactorProd w` vanishes at `0`. -/
@[scoped simp]
theorem primeFactorProd_zero {R : Type*} [CommRing R] (w : ℕ → R) : primeFactorProd w 0 = 0 := rfl
/-- On nonzero arguments `n ≠ 0`, `primeFactorProd w n` equals the prime-factorization product. -/
theorem primeFactorProd_of_ne_zero {R : Type*} [CommRing R] (w : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    primeFactorProd w n = ∏ p ∈ n.primeFactors, w p ^ n.factorization p := ite_eq_right hn
/-- `primeFactorProd w` maps `1` to `1`. -/
@[scoped simp]
theorem primeFactorProd_one {R : Type*} [CommRing R] (w : ℕ → R) : primeFactorProd w 1 = 1 := by
  rw [primeFactorProd_of_ne_zero w one_ne_zero, Nat.primeFactors_one, Finset.prod_empty]
/-- For every weight `w : ℕ → R`, `primeFactorProd w` is completely multiplicative. -/
theorem primeFactorProd_completelyMult {R : Type*} [CommRing R] (w : ℕ → R) :
    (primeFactorProd w).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨primeFactorProd_one w, ?_⟩
  intro m n hm hn
  have hfac : ∀ {x : ℕ}, x ≠ 0 →
      primeFactorProd w x = x.factorization.prod (fun p k ↦ w p ^ k) := by
    intro x hx
    rw [primeFactorProd_of_ne_zero w hx]
    rfl
  rw [hfac (mul_ne_zero hm hn), hfac hm, hfac hn, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
/-- At any prime `p`, `primeFactorProd w p = w p`. -/
theorem primeFactorProd_apply_prime {R : Type*} [CommRing R] (w : ℕ → R) {p : ℕ} (hp : p.Prime) :
    primeFactorProd w p = w p := by
  rw [primeFactorProd_of_ne_zero w hp.ne_zero, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, pow_one]
/-- Any completely multiplicative `f` agreeing with `w` on primes equals `primeFactorProd w`. -/
theorem eq_primeFactorProd_of_prime_vals {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    {w : ℕ → R} (hf : f.IsCompletelyMultiplicative) (hp : ∀ p : ℕ, p.Prime → f p = w p) :
    f = primeFactorProd w := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [hf.isMultiplicative.multiplicative_factorization f hn, primeFactorProd_of_ne_zero w hn]
    change (∏ p ∈ n.primeFactors, f (p ^ n.factorization p)) =
      ∏ p ∈ n.primeFactors, w p ^ n.factorization p
    refine Finset.prod_congr rfl (fun p hmem ↦ ?_)
    rw [hf.map_pow, hp p (Nat.prime_of_mem_primeFactors hmem)]
/-- If `w p ∈ {1, -1}` on primes, then `primeFactorProd w n ∈ {1, -1}` for all `n ≥ 1`. -/
theorem primeFactorProd_eq_one_or_neg_one {R : Type*} [CommRing R] {w : ℕ → R}
    (hw : ∀ p : ℕ, p.Prime → w p = 1 ∨ w p = -1) {n : ℕ} (hn : 1 ≤ n) :
    primeFactorProd w n = 1 ∨ primeFactorProd w n = -1 := by
  rw [primeFactorProd_of_ne_zero w (Nat.one_le_iff_ne_zero.mp hn)]
  refine pm_one_prod n.primeFactors (fun p ↦ w p ^ n.factorization p) (fun p hp ↦ ?_)
  exact pm_one_pow (hw p (Nat.prime_of_mem_primeFactors hp)) (n.factorization p)
end SignAndTemplate

/-! ### 2. Odd-prime modified real characters (`hudsonOddPrime`) -/

section OddPrimeFamily
/-- The finite set `{5, 7, 11, 13, 53}` of odd prime conductors in Hudson's classification. -/
def hudsonOddPrimes : Finset ℕ := {5, 7, 11, 13, 53}
/-- Definitional unfolding of `hudsonOddPrimes`. -/
theorem hudsonOddPrimes_def : hudsonOddPrimes = ({5, 7, 11, 13, 53} : Finset ℕ) := rfl
/-- Every element of `hudsonOddPrimes` is a prime natural number. -/
theorem prime_of_mem_hudsonOddPrimes {q : ℕ} (hq : q ∈ hudsonOddPrimes) : q.Prime := by
  fin_cases hq
  · decide
  · decide
  · decide
  · decide
  · decide
/-- Every element of `hudsonOddPrimes` satisfies `1 < q`. -/
theorem one_lt_of_mem_hudsonOddPrimes {q : ℕ} (hq : q ∈ hudsonOddPrimes) : 1 < q :=
  (prime_of_mem_hudsonOddPrimes hq).one_lt
/-- Every element of `hudsonOddPrimes` is distinct from `2`. -/
theorem ne_two_of_mem_hudsonOddPrimes {q : ℕ} (hq : q ∈ hudsonOddPrimes) : q ≠ 2 := by
  fin_cases hq
  · decide
  · decide
  · decide
  · decide
  · decide
/-- Hudson's odd-prime modified real character of modulus `q` and ramified value `ε : R`. -/
def hudsonOddPrime {R : Type*} [CommRing R] (q : ℕ) (ε : R) : ArithmeticFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (if p = q then ε else (jacobiSym (p : ℤ) q : R)) ^ n.factorization p,
   ite_eq_left rfl⟩
/-- Definitional unfolding of `hudsonOddPrime`. -/
theorem hudsonOddPrime_def {R : Type*} [CommRing R] (q : ℕ) (ε : R) (n : ℕ) :
    hudsonOddPrime q ε n = if n = 0 then 0 else
      ∏ p ∈ n.primeFactors,
        (if p = q then ε else (jacobiSym (p : ℤ) q : R)) ^ n.factorization p := rfl
/-- `hudsonOddPrime q ε` vanishes at `0`. -/
@[scoped simp]
theorem hudsonOddPrime_zero {R : Type*} [CommRing R] (q : ℕ) (ε : R) :
    hudsonOddPrime q ε 0 = 0 := rfl
/-- On nonzero arguments `n ≠ 0`, `hudsonOddPrime q ε n` expands as its prime-factor product. -/
theorem hudsonOddPrime_of_ne_zero {R : Type*} [CommRing R] (q : ℕ) (ε : R) {n : ℕ} (hn : n ≠ 0) :
    hudsonOddPrime q ε n =
      ∏ p ∈ n.primeFactors,
        (if p = q then ε else (jacobiSym (p : ℤ) q : R)) ^ n.factorization p := ite_eq_right hn
/-- `hudsonOddPrime q ε` maps `1` to `1`. -/
@[scoped simp]
theorem hudsonOddPrime_one {R : Type*} [CommRing R] (q : ℕ) (ε : R) :
    hudsonOddPrime q ε 1 = 1 := primeFactorProd_one _
/-- For every `q : ℕ` and `ε : R`, `hudsonOddPrime q ε` is completely multiplicative. -/
theorem hudsonOddPrime_completelyMult {R : Type*} [CommRing R] (q : ℕ) (ε : R) :
    (hudsonOddPrime q ε).IsCompletelyMultiplicative := primeFactorProd_completelyMult _
/-- Exact prime-value formula for `hudsonOddPrime q ε`. -/
theorem hudsonOddPrime_apply_prime {R : Type*} [CommRing R] (q : ℕ) (ε : R)
    (p : ℕ) (hp : p.Prime) :
    hudsonOddPrime q ε p = if p = q then ε else (jacobiSym (p : ℤ) q : R) :=
  primeFactorProd_apply_prime _ hp
/-- At a prime modulus `q`, `hudsonOddPrime q ε q = ε`. -/
theorem hudsonOddPrime_apply_self {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime) (ε : R) :
    hudsonOddPrime q ε q = ε := by
  rw [hudsonOddPrime_apply_prime q ε q hq, ite_eq_left rfl]
/-- At any prime `p ≠ q`, `hudsonOddPrime q ε p = (jacobiSym (p : ℤ) q : R)`. -/
theorem hudsonOddPrime_apply_prime_of_ne {R : Type*} [CommRing R] (q : ℕ) (ε : R)
    {p : ℕ} (hp : p.Prime) (hpq : p ≠ q) :
    hudsonOddPrime q ε p = (jacobiSym (p : ℤ) q : R) := by
  rw [hudsonOddPrime_apply_prime q ε p hp, ite_eq_right hpq]
/-- Uniqueness from prime values for `hudsonOddPrime`. -/
theorem eq_hudsonOddPrime_of_prime_vals {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    {q : ℕ} {ε : R} (hf : f.IsCompletelyMultiplicative)
    (hp : ∀ p : ℕ, p.Prime → f p = if p = q then ε else (jacobiSym (p : ℤ) q : R)) :
    f = hudsonOddPrime q ε := eq_primeFactorProd_of_prime_vals hf hp
/-- When `q` is prime and `ε = 1 ∨ ε = -1`, `hudsonOddPrime q ε n` lies in `{1, -1}` on `n ≥ 1`. -/
theorem hudsonOddPrime_eq_one_or_neg_one {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime)
    {ε : R} (hε : ε = 1 ∨ ε = -1) :
    ∀ n ≥ 1, hudsonOddPrime q ε n = 1 ∨ hudsonOddPrime q ε n = -1 := by
  intro n hn
  refine primeFactorProd_eq_one_or_neg_one (fun p hp ↦ ?_) hn
  by_cases hpq : p = q
  · rw [ite_eq_left hpq]
    exact hε
  · rw [ite_eq_right hpq]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hg : Int.gcd (p : ℤ) q = 1 := by rw [Int.gcd_natCast_natCast, hcop]
    rcases jacobiSym.eq_one_or_neg_one hg with h1 | h1
    · left
      rw [h1, Int.cast_one]
    · right
      rw [h1, Int.cast_neg, Int.cast_one]
/-- For `q ∈ {5, 7, 11, 13, 53}` and `ε ∈ {1, -1}`, `hudsonOddPrime q ε n ∈ {1, -1}` on `n ≥ 1`. -/
theorem hudsonOddPrime_pm_one_of_mem {R : Type*} [CommRing R] {q : ℕ}
    (hq : q ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) {ε : R} (hε : ε = 1 ∨ ε = -1) :
    ∀ n ≥ 1, hudsonOddPrime q ε n = 1 ∨ hudsonOddPrime q ε n = -1 :=
  hudsonOddPrime_eq_one_or_neg_one (prime_of_mem_hudsonOddPrimes hq) hε
private lemma nat_prod_jacobiSym {R : Type*} [CommRing R] (q : ℕ) {ι : Type*}
    (s : Finset ι) (g : ι → ℕ) :
    (jacobiSym ((∏ i ∈ s, g i : ℕ) : ℤ) q : R) =
      ∏ i ∈ s, (jacobiSym (g i : ℤ) q : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul,
      Finset.prod_insert has, ih]
/-- On `u ≥ 1` with `¬ q ∣ u`, `hudsonOddPrime q ε u = (jacobiSym (u : ℤ) q : R)`. -/
theorem hudsonOddPrime_of_not_dvd {R : Type*} [CommRing R] (q : ℕ) (ε : R) {u : ℕ}
    (hu : 1 ≤ u) (hqu : ¬ q ∣ u) :
    hudsonOddPrime q ε u = (jacobiSym (u : ℤ) q : R) := by
  have hne : u ≠ 0 := Nat.one_le_iff_ne_zero.mp hu
  rw [hudsonOddPrime_of_ne_zero q ε hne]
  have hrhs : (jacobiSym (u : ℤ) q : R) =
      (jacobiSym ((∏ p ∈ u.primeFactors, p ^ u.factorization p : ℕ) : ℤ) q : R) :=
    congrArg (fun m : ℕ ↦ (jacobiSym (m : ℤ) q : R)) (Nat.prod_primeFactors_pow_factorization hne)
  rw [hrhs, nat_prod_jacobiSym q u.primeFactors (fun p ↦ p ^ u.factorization p)]
  refine Finset.prod_congr rfl (fun p hp ↦ ?_)
  have hne_pq : p ≠ q := fun heq ↦ hqu (heq ▸ Nat.dvd_of_mem_primeFactors hp)
  rw [ite_eq_right hne_pq, Nat.cast_pow, jacobiSym.pow_left, Int.cast_pow]
/-- Explicit `q`-adic valuation / coprime-part formula for `hudsonOddPrime`. -/
theorem hudsonOddPrime_pow_mul_of_not_dvd {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime)
    (ε : R) (a : ℕ) {u : ℕ} (hu : 1 ≤ u) (hqu : ¬ q ∣ u) :
    hudsonOddPrime q ε (q ^ a * u) = ε ^ a * (jacobiSym (u : ℤ) q : R) := by
  have hcm := hudsonOddPrime_completelyMult (R := R) q ε
  rw [hcm.map_mul, hcm.map_pow, hudsonOddPrime_apply_self hq ε,
    hudsonOddPrime_of_not_dvd q ε hu hqu]
end OddPrimeFamily

/-! ### 3. Conductor-`4` modified real characters (`hudsonModFour`) and `hudsonDyadic` -/

section ModFourAndDyadic
/-- Hudson's conductor-`4` modified real character with ramified value `ε : R` at `2`. -/
def hudsonModFour {R : Type*} [CommRing R] (ε : R) : ArithmeticFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) ^ n.factorization p,
   ite_eq_left rfl⟩
/-- Definitional unfolding of `hudsonModFour`. -/
theorem hudsonModFour_def {R : Type*} [CommRing R] (ε : R) (n : ℕ) :
    hudsonModFour ε n = if n = 0 then 0 else
      ∏ p ∈ n.primeFactors,
        (if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) ^ n.factorization p := rfl
/-- `hudsonModFour ε` vanishes at `0`. -/
@[scoped simp]
theorem hudsonModFour_zero {R : Type*} [CommRing R] (ε : R) : hudsonModFour ε 0 = 0 := rfl
/-- On nonzero arguments `n ≠ 0`, `hudsonModFour ε n` expands as its prime-factor product. -/
theorem hudsonModFour_of_ne_zero {R : Type*} [CommRing R] (ε : R) {n : ℕ} (hn : n ≠ 0) :
    hudsonModFour ε n =
      ∏ p ∈ n.primeFactors,
        (if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) ^ n.factorization p := ite_eq_right hn
/-- `hudsonModFour ε` maps `1` to `1`. -/
@[scoped simp]
theorem hudsonModFour_one {R : Type*} [CommRing R] (ε : R) :
    hudsonModFour ε 1 = 1 := primeFactorProd_one _
/-- For every `ε : R`, `hudsonModFour ε` is completely multiplicative. -/
theorem hudsonModFour_completelyMult {R : Type*} [CommRing R] (ε : R) :
    (hudsonModFour ε).IsCompletelyMultiplicative := primeFactorProd_completelyMult _
/-- Exact prime-value formula for `hudsonModFour ε`. -/
theorem hudsonModFour_apply_prime {R : Type*} [CommRing R] (ε : R) (p : ℕ) (hp : p.Prime) :
    hudsonModFour ε p = if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R) :=
  primeFactorProd_apply_prime _ hp
/-- At the prime `2`, `hudsonModFour ε 2 = ε`. -/
theorem hudsonModFour_apply_two {R : Type*} [CommRing R] (ε : R) : hudsonModFour ε 2 = ε := by
  rw [hudsonModFour_apply_prime ε 2 Nat.prime_two, ite_eq_left rfl]
/-- Uniqueness from prime values for `hudsonModFour`. -/
theorem eq_hudsonModFour_of_prime_vals {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    {ε : R} (hf : f.IsCompletelyMultiplicative)
    (hp : ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) :
    f = hudsonModFour ε := eq_primeFactorProd_of_prime_vals hf hp
/-- When `ε = 1 ∨ ε = -1`, `hudsonModFour ε n` lies in `{1, -1}` for every `n ≥ 1`. -/
theorem hudsonModFour_eq_one_or_neg_one {R : Type*} [CommRing R] {ε : R} (hε : ε = 1 ∨ ε = -1) :
    ∀ n ≥ 1, hudsonModFour ε n = 1 ∨ hudsonModFour ε n = -1 := by
  intro n hn
  refine primeFactorProd_eq_one_or_neg_one (fun p hp ↦ ?_) hn
  by_cases hp2 : p = 2
  · rw [ite_eq_left hp2]
    exact hε
  · rw [ite_eq_right hp2]
    have hmod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega : ¬ p % 2 = 0)]
    by_cases h4 : p % 4 = 1
    · left
      rw [ite_eq_left h4, Int.cast_one]
    · right
      rw [ite_eq_right h4, Int.cast_neg, Int.cast_one]
private lemma nat_prod_chi4 {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (g : ι → ℕ) :
    (ZMod.χ₄ ((∏ i ∈ s, g i : ℕ) : ZMod 4) : R) =
      ∏ i ∈ s, (ZMod.χ₄ (g i : ZMod 4) : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Nat.cast_mul, map_mul, Int.cast_mul,
      Finset.prod_insert has, ih]
/-- On odd `u ≥ 1` (`¬ 2 ∣ u`), `hudsonModFour ε u = (ZMod.χ₄ (u : ZMod 4) : R)`. -/
theorem hudsonModFour_of_not_two_dvd {R : Type*} [CommRing R] (ε : R) {u : ℕ}
    (hu : 1 ≤ u) (hu2 : ¬ 2 ∣ u) :
    hudsonModFour ε u = (ZMod.χ₄ (u : ZMod 4) : R) := by
  have hne : u ≠ 0 := Nat.one_le_iff_ne_zero.mp hu
  rw [hudsonModFour_of_ne_zero ε hne]
  have hrhs : (ZMod.χ₄ (u : ZMod 4) : R) =
      (ZMod.χ₄ ((∏ p ∈ u.primeFactors, p ^ u.factorization p : ℕ) : ZMod 4) : R) :=
    congrArg (fun m : ℕ ↦ (ZMod.χ₄ (m : ZMod 4) : R)) (Nat.prod_primeFactors_pow_factorization hne)
  rw [hrhs, nat_prod_chi4 u.primeFactors (fun p ↦ p ^ u.factorization p)]
  refine Finset.prod_congr rfl (fun p hp ↦ ?_)
  have hp2 : p ≠ 2 := fun heq ↦ hu2 (heq ▸ Nat.dvd_of_mem_primeFactors hp)
  rw [ite_eq_right hp2, Nat.cast_pow, map_pow, Int.cast_pow]
/-- Explicit `2`-adic valuation / odd-part formula for `hudsonModFour`. -/
theorem hudsonModFour_pow_mul_of_not_two_dvd {R : Type*} [CommRing R] (ε : R) (a : ℕ) {u : ℕ}
    (hu : 1 ≤ u) (hu2 : ¬ 2 ∣ u) :
    hudsonModFour ε (2 ^ a * u) = ε ^ a * (ZMod.χ₄ (u : ZMod 4) : R) := by
  have hcm := hudsonModFour_completelyMult (R := R) ε
  rw [hcm.map_mul, hcm.map_pow, hudsonModFour_apply_two ε, hudsonModFour_of_not_two_dvd ε hu hu2]
/-- Hudson's dyadic parity character `(-1) ^ v_2(n)` (`0` at `0`). -/
def hudsonDyadic {R : Type*} [CommRing R] : ArithmeticFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else (-1 : R) ^ n.factorization 2, ite_eq_left rfl⟩
/-- Definitional unfolding of `hudsonDyadic`. -/
theorem hudsonDyadic_def {R : Type*} [CommRing R] (n : ℕ) :
    (hudsonDyadic : ArithmeticFunction R) n =
      if n = 0 then 0 else (-1 : R) ^ n.factorization 2 := rfl
/-- `hudsonDyadic` vanishes at `0`. -/
@[scoped simp]
theorem hudsonDyadic_zero {R : Type*} [CommRing R] :
    (hudsonDyadic : ArithmeticFunction R) 0 = 0 := rfl
/-- On nonzero arguments `n ≠ 0`, `hudsonDyadic n = (-1 : R) ^ n.factorization 2`. -/
theorem hudsonDyadic_of_ne_zero {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    (hudsonDyadic : ArithmeticFunction R) n = (-1 : R) ^ n.factorization 2 := ite_eq_right hn
/-- `hudsonDyadic` maps `1` to `1`. -/
@[scoped simp]
theorem hudsonDyadic_one {R : Type*} [CommRing R] :
    (hudsonDyadic : ArithmeticFunction R) 1 = 1 := by
  rw [hudsonDyadic_of_ne_zero one_ne_zero, Nat.factorization_one, Finsupp.coe_zero,
    Pi.zero_apply, pow_zero]
/-- `hudsonDyadic` is completely multiplicative over any commutative ring `R`. -/
theorem hudsonDyadic_completelyMult {R : Type*} [CommRing R] :
    (hudsonDyadic : ArithmeticFunction R).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨hudsonDyadic_one, ?_⟩
  intro m n hm hn
  rw [hudsonDyadic_of_ne_zero (mul_ne_zero hm hn), hudsonDyadic_of_ne_zero hm,
    hudsonDyadic_of_ne_zero hn, Nat.factorization_mul hm hn, Finsupp.coe_add,
    Pi.add_apply, pow_add]
/-- Exact prime-value formula for `hudsonDyadic`: `-1` at `2` and `1` at every odd prime. -/
theorem hudsonDyadic_apply_prime {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) :
    (hudsonDyadic : ArithmeticFunction R) p = if p = 2 then -1 else 1 := by
  rw [hudsonDyadic_of_ne_zero hp.ne_zero]
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl, Nat.Prime.factorization_self Nat.prime_two, pow_one]
  · rw [ite_eq_right hp2, hp.factorization, Finsupp.single_eq_of_ne (Ne.symm hp2), pow_zero]
/-- At the prime `2`, `hudsonDyadic 2 = -1`. -/
theorem hudsonDyadic_apply_two {R : Type*} [CommRing R] :
    (hudsonDyadic : ArithmeticFunction R) 2 = -1 := by
  rw [hudsonDyadic_apply_prime 2 Nat.prime_two, ite_eq_left rfl]
/-- Uniqueness from prime values for `hudsonDyadic`. -/
theorem eq_hudsonDyadic_of_prime_vals {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsCompletelyMultiplicative)
    (hp : ∀ p : ℕ, p.Prime → f p = if p = 2 then -1 else 1) : f = hudsonDyadic := by
  have hf_eq := eq_primeFactorProd_of_prime_vals hf hp
  have hd_eq := eq_primeFactorProd_of_prime_vals
    (hudsonDyadic_completelyMult (R := R)) (hudsonDyadic_apply_prime (R := R))
  exact hf_eq.trans hd_eq.symm
/-- `hudsonDyadic n` takes values in `{1, -1}` for all `n ≥ 1`. -/
theorem hudsonDyadic_eq_one_or_neg_one {R : Type*} [CommRing R] :
    ∀ n ≥ 1, (hudsonDyadic : ArithmeticFunction R) n = 1 ∨
      (hudsonDyadic : ArithmeticFunction R) n = -1 := by
  intro n hn
  rw [hudsonDyadic_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)]
  exact pm_one_pow (Or.inr rfl) (n.factorization 2)
/-- On odd positive integers `u ≥ 1` (`¬ 2 ∣ u`), `hudsonDyadic u = 1`. -/
theorem hudsonDyadic_of_not_two_dvd {R : Type*} [CommRing R] {u : ℕ}
    (hu : 1 ≤ u) (hu2 : ¬ 2 ∣ u) : (hudsonDyadic : ArithmeticFunction R) u = 1 := by
  rw [hudsonDyadic_of_ne_zero (Nat.one_le_iff_ne_zero.mp hu),
    Nat.factorization_eq_zero_of_not_dvd hu2, pow_zero]
/-- Explicit `2`-adic valuation formula for `hudsonDyadic`. -/
theorem hudsonDyadic_pow_mul_of_not_two_dvd {R : Type*} [CommRing R] (a : ℕ) {u : ℕ}
    (hu : 1 ≤ u) (hu2 : ¬ 2 ∣ u) :
    (hudsonDyadic : ArithmeticFunction R) (2 ^ a * u) = (-1 : R) ^ a := by
  have hcm := hudsonDyadic_completelyMult (R := R)
  rw [hcm.map_mul, hcm.map_pow, hudsonDyadic_apply_two, hudsonDyadic_of_not_two_dvd hu hu2, mul_one]
end ModFourAndDyadic

/-! ### 4. Attainment of consecutive `+1` triples for all `13` Hudson profiles -/

section ConsecutiveTriples
private lemma odd_coprime_eq_one {R : Type*} [CommRing R] {q u : ℕ} (ε : R)
    (hu : 1 ≤ u) (hqu : ¬ q ∣ u) (hj : jacobiSym (u : ℤ) q = 1) :
    hudsonOddPrime q ε u = 1 := by
  rw [hudsonOddPrime_of_not_dvd q ε hu hqu, hj, Int.cast_one]
private lemma odd_ramified_neg_eq_one {R : Type*} [CommRing R] {q u : ℕ} (hq : q.Prime)
    (hu : 1 ≤ u) (hqu : ¬ q ∣ u) (hj : jacobiSym (u : ℤ) q = -1) :
    hudsonOddPrime q (-1 : R) (q * u) = 1 := by
  have hpow : q * u = q ^ 1 * u := by rw [pow_one]
  rw [hpow, hudsonOddPrime_pow_mul_of_not_dvd hq (-1 : R) 1 hu hqu, pow_one, hj,
    Int.cast_neg, Int.cast_one, neg_mul_neg, mul_one]
private lemma mk_triple {R : Type*} [Zero R] [One R] {f : ArithmeticFunction R} {n : ℕ}
    (h1 : f (n + 1) = 1) (h2 : f (n + 2) = 1) (h3 : f (n + 3) = 1) :
    ∀ j ∈ Finset.Icc 1 3, f (n + j) = 1 := by
  intro j hj
  fin_cases hj
  · exact h1
  · exact h2
  · exact h3
/-- `hudsonOddPrime 5 1` attains three consecutive `+1` values at `n = 3` (`4, 5, 6`). -/
theorem triple_hudsonOddPrime_five_one {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 5 (1 : R) (3 + j) = 1 :=
  mk_triple (odd_coprime_eq_one (1 : R) (by decide) (by decide) (by norm_num))
    (hudsonOddPrime_apply_self (by decide : Nat.Prime 5) (1 : R))
    (odd_coprime_eq_one (1 : R) (by decide) (by decide) (by norm_num))
/-- `hudsonOddPrime 5 (-1)` attains three consecutive `+1` values at `n = 8` (`9, 10, 11`). -/
theorem triple_hudsonOddPrime_five_neg_one {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 5 (-1 : R) (8 + j) = 1 :=
  mk_triple (odd_coprime_eq_one (-1 : R) (by decide) (by decide) (by norm_num))
    (odd_ramified_neg_eq_one (q := 5) (u := 2) (by decide) (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one (-1 : R) (by decide) (by decide) (by norm_num))
/-- `hudsonOddPrime 7 1` attains three consecutive `+1` values at `n = 6` (`7, 8, 9`). -/
theorem triple_hudsonOddPrime_seven_one {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 7 (1 : R) (6 + j) = 1 :=
  mk_triple (hudsonOddPrime_apply_self (by decide : Nat.Prime 7) (1 : R))
    (odd_coprime_eq_one (1 : R) (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one (1 : R) (by decide) (by decide) (by norm_num))
/-- `hudsonOddPrime 7 (-1)` attains three consecutive `+1` values at `n = 20` (`21, 22, 23`). -/
theorem triple_hudsonOddPrime_seven_neg_one {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 7 (-1 : R) (20 + j) = 1 :=
  mk_triple
    (odd_ramified_neg_eq_one (q := 7) (u := 3) (by decide) (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one (-1 : R) (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one (-1 : R) (by decide) (by decide) (by norm_num))
/-- For every `ε : R`, `hudsonOddPrime 11 ε` attains three consecutive `+1` values at `n = 2`. -/
theorem triple_hudsonOddPrime_eleven {R : Type*} [CommRing R] (ε : R) :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 11 ε (2 + j) = 1 :=
  mk_triple (odd_coprime_eq_one ε (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one ε (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one ε (by decide) (by decide) (by norm_num))
/-- `hudsonOddPrime 13 1` attains three consecutive `+1` values at `n = 11` (`12, 13, 14`). -/
theorem triple_hudsonOddPrime_thirteen_one {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 13 (1 : R) (11 + j) = 1 :=
  mk_triple (odd_coprime_eq_one (1 : R) (by decide) (by decide) (by norm_num))
    (hudsonOddPrime_apply_self (by decide : Nat.Prime 13) (1 : R))
    (odd_coprime_eq_one (1 : R) (by decide) (by decide) (by norm_num))
/-- `hudsonOddPrime 13 (-1)` attains three consecutive `+1` values at `n = 24` (`25, 26, 27`). -/
theorem triple_hudsonOddPrime_thirteen_neg {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 13 (-1 : R) (24 + j) = 1 :=
  mk_triple (odd_coprime_eq_one (-1 : R) (by decide) (by decide) (by norm_num))
    (odd_ramified_neg_eq_one (q := 13) (u := 2) (by decide) (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one (-1 : R) (by decide) (by decide) (by norm_num))
/-- For every `ε : R`, `hudsonOddPrime 53 ε` attains three consecutive `+1` values at `n = 8`. -/
theorem triple_hudsonOddPrime_fiftyThree {R : Type*} [CommRing R] (ε : R) :
    ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime 53 ε (8 + j) = 1 :=
  mk_triple (odd_coprime_eq_one ε (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one ε (by decide) (by decide) (by norm_num))
    (odd_coprime_eq_one ε (by decide) (by decide) (by norm_num))
/-- Every odd-prime Hudson character (`q ∈ {5, 7, 11, 13, 53}`, `ε ∈ {1, -1}`) attains three
consecutive `+1` values. -/
theorem exists_triple_hudsonOddPrime {R : Type*} [CommRing R] {q : ℕ}
    (hq : q ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) {ε : R} (hε : ε = 1 ∨ ε = -1) :
    ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, hudsonOddPrime q ε (n + j) = 1 := by
  fin_cases hq
  · rcases hε with rfl | rfl
    · exact ⟨3, triple_hudsonOddPrime_five_one⟩
    · exact ⟨8, triple_hudsonOddPrime_five_neg_one⟩
  · rcases hε with rfl | rfl
    · exact ⟨6, triple_hudsonOddPrime_seven_one⟩
    · exact ⟨20, triple_hudsonOddPrime_seven_neg_one⟩
  · exact ⟨2, triple_hudsonOddPrime_eleven ε⟩
  · rcases hε with rfl | rfl
    · exact ⟨11, triple_hudsonOddPrime_thirteen_one⟩
    · exact ⟨24, triple_hudsonOddPrime_thirteen_neg⟩
  · exact ⟨8, triple_hudsonOddPrime_fiftyThree ε⟩
/-- `hudsonModFour 1` attains three consecutive `+1` values at `n = 7` (`8, 9, 10`). -/
theorem triple_hudsonModFour_one {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonModFour (1 : R) (7 + j) = 1 :=
  mk_triple
    (by
      change hudsonModFour (1 : R) (2 ^ 3 * 1) = 1
      rw [hudsonModFour_pow_mul_of_not_two_dvd (1 : R) 3 (by decide) (by decide), one_pow,
        Nat.cast_one, map_one, Int.cast_one, mul_one])
    (by
      rw [hudsonModFour_of_not_two_dvd (1 : R) (by decide) (by decide),
        ZMod.χ₄_nat_one_mod_four (by decide), Int.cast_one])
    (by
      change hudsonModFour (1 : R) (2 ^ 1 * 5) = 1
      rw [hudsonModFour_pow_mul_of_not_two_dvd (1 : R) 1 (by decide) (by decide),
        one_pow, ZMod.χ₄_nat_one_mod_four (by decide), Int.cast_one, mul_one])
/-- `hudsonModFour (-1)` attains three consecutive `+1` values at `n = 3` (`4, 5, 6`). -/
theorem triple_hudsonModFour_neg_one {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, hudsonModFour (-1 : R) (3 + j) = 1 :=
  mk_triple
    (by
      change hudsonModFour (-1 : R) (2 ^ 2 * 1) = 1
      rw [hudsonModFour_pow_mul_of_not_two_dvd (-1 : R) 2 (by decide) (by decide), neg_one_sq,
        Nat.cast_one, map_one, Int.cast_one, mul_one])
    (by
      rw [hudsonModFour_of_not_two_dvd (-1 : R) (by decide) (by decide),
        ZMod.χ₄_nat_one_mod_four (by decide), Int.cast_one])
    (by
      change hudsonModFour (-1 : R) (2 ^ 1 * 3) = 1
      rw [hudsonModFour_pow_mul_of_not_two_dvd (-1 : R) 1 (by decide) (by decide),
        pow_one, ZMod.χ₄_nat_three_mod_four (by decide), Int.cast_neg, Int.cast_one, neg_mul_neg,
        mul_one])
/-- Both conductor-`4` Hudson characters (`ε ∈ {1, -1}`) attain three consecutive `+1` values. -/
theorem exists_triple_hudsonModFour {R : Type*} [CommRing R] {ε : R} (hε : ε = 1 ∨ ε = -1) :
    ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, hudsonModFour ε (n + j) = 1 := by
  rcases hε with rfl | rfl
  · exact ⟨7, triple_hudsonModFour_one⟩
  · exact ⟨3, triple_hudsonModFour_neg_one⟩
/-- `hudsonDyadic` attains three consecutive `+1` values at `n = 2` (`3, 4, 5`). -/
theorem triple_hudsonDyadic {R : Type*} [CommRing R] :
    ∀ j ∈ Finset.Icc 1 3, (hudsonDyadic : ArithmeticFunction R) (2 + j) = 1 :=
  mk_triple (hudsonDyadic_of_not_two_dvd (by decide) (by decide))
    (by
      change (hudsonDyadic : ArithmeticFunction R) (2 ^ 2 * 1) = 1
      rw [hudsonDyadic_pow_mul_of_not_two_dvd 2 (by decide) (by decide), neg_one_sq])
    (hudsonDyadic_of_not_two_dvd (by decide) (by decide))
/-- `hudsonDyadic` attains a consecutive `+1` triple over every commutative ring `R`. -/
theorem exists_triple_hudsonDyadic {R : Type*} [CommRing R] :
    ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, (hudsonDyadic : ArithmeticFunction R) (n + j) = 1 :=
  ⟨2, triple_hudsonDyadic⟩
end ConsecutiveTriples

/-! ### 5. Modular quadruple obstructions and complete converse of Hudson's conjecture -/

section QuadrupleOmissionAndConverse
private lemma jacobiSym_eq_neg_one_of_pow_mod {q m : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hmod : m ^ (q / 2) % q = q - 1) : jacobiSym (m : ℤ) q = -1 := by
  have hfact : Fact q.Prime := ⟨hq⟩
  have hleg := legendreSym.eq_pow q (m : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym q (m : ℤ)] at hleg
  have hcast_pow : ((m : ℤ) : ZMod q) ^ (q / 2) = (-1 : ZMod q) := by
    rw [Int.cast_natCast, ← Nat.cast_pow, ← ZMod.natCast_mod, hmod]
    apply eq_neg_of_add_eq_zero_left
    have hadd : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1) + 1 : ℕ) : ZMod q) := by
      push_cast
      rfl
    rw [hadd, Nat.sub_add_cancel (by omega : 1 ≤ q), ZMod.natCast_self]
  rw [hcast_pow] at hleg
  rcases jacobiSym.trichotomy (m : ℤ) q with h0 | h1 | hm1
  · rw [h0, Int.cast_zero] at hleg
    have h10 : ((1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_one]
      exact neg_eq_zero.mp hleg.symm
    exact absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 q).mp h10)) (by omega)
  · rw [h1, Int.cast_one] at hleg
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      calc
        ((2 : ℕ) : ZMod q) = 1 + 1 := by norm_num
        _ = 1 + (-1) := congrArg (1 + ·) hleg
        _ = 0 := add_neg_cancel 1
    exact absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h20)) (by omega)
  · exact hm1
private lemma exists_pow_mod_five :
    ∀ r ∈ Finset.range 5, ∃ j ∈ Finset.Icc (1 : ℕ) 4, (r + j) ^ 2 % 5 = 4 := by decide
private lemma exists_pow_mod_seven :
    ∀ r ∈ Finset.range 7, ∃ j ∈ Finset.Icc (1 : ℕ) 4, (r + j) ^ 3 % 7 = 6 := by decide
private lemma exists_pow_mod_eleven :
    ∀ r ∈ Finset.range 11, ∃ j ∈ Finset.Icc (1 : ℕ) 4, (r + j) ^ 5 % 11 = 10 := by decide
private lemma exists_pow_mod_thirteen :
    ∀ r ∈ Finset.range 13, ∃ j ∈ Finset.Icc (1 : ℕ) 4, (r + j) ^ 6 % 13 = 12 := by decide
private lemma exists_pow_mod_fiftyThree :
    ∀ r ∈ Finset.range 53, ∃ j ∈ Finset.Icc (1 : ℕ) 4, (r + j) ^ 26 % 53 = 52 := by decide
/-- Every residue mod `q ∈ {5, 7, 11, 13, 53}` has a nonresidue among `r + 1..r + 4`. -/
theorem exists_jacobiSym_neg_one_four_step {q : ℕ}
    (hq : q ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) {r : ℕ} (hr : r < q) :
    ∃ j ∈ Finset.Icc (1 : ℕ) 4, jacobiSym ((r + j : ℕ) : ℤ) q = -1 := by
  have hmem : r ∈ Finset.range q := Finset.mem_range.mpr hr
  fin_cases hq
  · obtain ⟨j, hj, hp⟩ := exists_pow_mod_five r hmem
    exact ⟨j, hj, jacobiSym_eq_neg_one_of_pow_mod (by decide) (by decide) hp⟩
  · obtain ⟨j, hj, hp⟩ := exists_pow_mod_seven r hmem
    exact ⟨j, hj, jacobiSym_eq_neg_one_of_pow_mod (by decide) (by decide) hp⟩
  · obtain ⟨j, hj, hp⟩ := exists_pow_mod_eleven r hmem
    exact ⟨j, hj, jacobiSym_eq_neg_one_of_pow_mod (by decide) (by decide) hp⟩
  · obtain ⟨j, hj, hp⟩ := exists_pow_mod_thirteen r hmem
    exact ⟨j, hj, jacobiSym_eq_neg_one_of_pow_mod (by decide) (by decide) hp⟩
  · obtain ⟨j, hj, hp⟩ := exists_pow_mod_fiftyThree r hmem
    exact ⟨j, hj, jacobiSym_eq_neg_one_of_pow_mod (by decide) (by decide) hp⟩
/-- For `q ∈ {5, 7, 11, 13, 53}`, `hudsonOddPrime q ε` hits `-1` on every block `n + 1..n + 4`. -/
theorem exists_neg_one_four_hudsonOddPrime {R : Type*} [CommRing R] {q : ℕ}
    (hq : q ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) (ε : R) (n : ℕ) :
    ∃ j ∈ Finset.Icc 1 4, hudsonOddPrime q ε (n + j) = -1 := by
  have hq1 : 1 < q := one_lt_of_mem_hudsonOddPrimes hq
  obtain ⟨j, hj, hjac⟩ :=
    exists_jacobiSym_neg_one_four_step hq (Nat.mod_lt n (Nat.zero_lt_of_lt hq1))
  refine ⟨j, hj, ?_⟩
  have hnat : (n + j) % q = (n % q + j) % q := by
    rw [Nat.add_mod (n % q), Nat.mod_mod, ← Nat.add_mod]
  have hmod : (((n + j : ℕ) : ℤ) % (q : ℤ)) = (((n % q + j : ℕ) : ℤ) % (q : ℤ)) := by
    rw [← Int.natCast_emod, ← Int.natCast_emod, hnat]
  have hjac_nj : jacobiSym ((n + j : ℕ) : ℤ) q = -1 := jacobiSym.mod_left' hmod ▸ hjac
  have hnot_dvd : ¬ q ∣ (n + j) := by
    intro hdvd
    have hzmod : ((n + j : ℕ) : ℤ) % (q : ℤ) = 0 :=
      Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr hdvd)
    rw [jacobiSym.mod_left, hzmod, jacobiSym.zero_left hq1] at hjac_nj
    omega
  have hj1 : 1 ≤ n + j := by
    have hj_ge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    omega
  rw [hudsonOddPrime_of_not_dvd q ε hj1 hnot_dvd, hjac_nj, Int.cast_neg, Int.cast_one]
/-- Over `[CommRing R] [NeZero (2 : R)]`, `hudsonOddPrime q ε` omits `+1` quadruples. -/
theorem not_exists_quadruple_hudsonOddPrime {R : Type*} [CommRing R] [NeZero (2 : R)] {q : ℕ}
    (hq : q ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) (ε : R) :
    ¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, hudsonOddPrime q ε (n + j) = 1 := by
  rintro ⟨n, hn⟩
  obtain ⟨j, hj, hneg⟩ := exists_neg_one_four_hudsonOddPrime (R := R) hq ε n
  exact neg_one_ne_one_of_neZero_two (hneg.symm.trans (hn j hj))
/-- `hudsonModFour ε` hits `-1` on every block `n + 1..n + 4` via `(n + j) % 4 = 3`. -/
theorem exists_neg_one_four_hudsonModFour {R : Type*} [CommRing R] (ε : R) (n : ℕ) :
    ∃ j ∈ Finset.Icc 1 4, hudsonModFour ε (n + j) = -1 := by
  refine ⟨(6 - n % 4) % 4 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [hudsonModFour_of_not_two_dvd ε (by omega) (by omega),
    ZMod.χ₄_nat_three_mod_four (by omega), Int.cast_neg, Int.cast_one]
/-- Over `[CommRing R] [NeZero (2 : R)]`, `hudsonModFour ε` omits four consecutive `+1` values. -/
theorem not_exists_quadruple_hudsonModFour {R : Type*} [CommRing R] [NeZero (2 : R)] (ε : R) :
    ¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, hudsonModFour ε (n + j) = 1 := by
  rintro ⟨n, hn⟩
  obtain ⟨j, hj, hneg⟩ := exists_neg_one_four_hudsonModFour (R := R) ε n
  exact neg_one_ne_one_of_neZero_two (hneg.symm.trans (hn j hj))
/-- `hudsonDyadic` hits `-1` on every block `n + 1..n + 4` via `(n + j) % 4 = 2`. -/
theorem exists_neg_one_four_hudsonDyadic {R : Type*} [CommRing R] (n : ℕ) :
    ∃ j ∈ Finset.Icc 1 4, (hudsonDyadic : ArithmeticFunction R) (n + j) = -1 := by
  refine ⟨(5 - n % 4) % 4 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hdecomp : n + ((5 - n % 4) % 4 + 1) = 2 ^ 1 * ((n + ((5 - n % 4) % 4 + 1)) / 2) := by omega
  rw [hdecomp, hudsonDyadic_pow_mul_of_not_two_dvd 1 (by omega) (by omega), pow_one]
/-- Over `[CommRing R] [NeZero (2 : R)]`, `hudsonDyadic` omits four consecutive `+1` values. -/
theorem not_exists_quadruple_hudsonDyadic {R : Type*} [CommRing R] [NeZero (2 : R)] :
    ¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, (hudsonDyadic : ArithmeticFunction R) (n + j) = 1 := by
  rintro ⟨n, hn⟩
  obtain ⟨j, hj, hneg⟩ := exists_neg_one_four_hudsonDyadic (R := R) n
  exact neg_one_ne_one_of_neZero_two (hneg.symm.trans (hn j hj))
/-- Predicate asserting that `f` attains `k` consecutive `+1` values at `n + 1..n + k`. -/
def HasConsecutiveOnes {R : Type*} [Zero R] [One R] (k : ℕ) (f : ArithmeticFunction R) : Prop :=
  ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 k, f (n + j) = 1
/-- Predicate asserting that `f` attains three consecutive `+1` values and omits four. -/
def HasMaxSignRunThree {R : Type*} [Zero R] [One R] (f : ArithmeticFunction R) : Prop :=
  HasConsecutiveOnes 3 f ∧ ¬ HasConsecutiveOnes 4 f
/-- First branch of Hudson's prime profile (`q ∈ {5, 7, 11, 13, 53}`, `ε ∈ {1, -1}`). -/
def IsHudsonOddBranch {R : Type*} [CommRing R] (f : ArithmeticFunction R) : Prop :=
  ∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
    ∀ p : ℕ, p.Prime → f p = if p = q then ε else (jacobiSym (p : ℤ) q : R)
/-- Second branch of Hudson's prime-value classification (conductor `4`, `ε ∈ {1, -1}` at `2`). -/
def IsHudsonModFourBranch {R : Type*} [CommRing R] (f : ArithmeticFunction R) : Prop :=
  ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
    ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)
/-- Third branch of Hudson's prime-value classification (`-1` at `2` and `+1` at odd primes). -/
def IsHudsonDyadicBranch {R : Type*} [CommRing R] (f : ArithmeticFunction R) : Prop :=
  ∀ p : ℕ, p.Prime → f p = if p = 2 then -1 else 1
/-- Three-branch prime-value disjunction characterizing Hudson's thirteen character profiles. -/
def IsHudsonPrimeProfile {R : Type*} [CommRing R] (f : ArithmeticFunction R) : Prop :=
  IsHudsonOddBranch f ∨ IsHudsonModFourBranch f ∨ IsHudsonDyadicBranch f
/-- Complete unconditional converse of Hudson's conjecture over `[CommRing R] [NeZero (2 : R)]`. -/
theorem length_three_of_hudson_profile {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hprof :
      (∃ q ∈ ({5, 7, 11, 13, 53} : Finset ℕ), ∃ ε : R,
        ∀ p : ℕ, p.Prime → f p = if p = q then ε else (jacobiSym (p : ℤ) q : R)) ∨
      (∃ ε : R, ∀ p : ℕ, p.Prime → f p = if p = 2 then ε else (ZMod.χ₄ (p : ZMod 4) : R)) ∨
      (∀ p : ℕ, p.Prime → f p = if p = 2 then -1 else 1)) :
    (∃ n : ℕ, ∀ j ∈ Finset.Icc 1 3, f (n + j) = 1) ∧
      (¬ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) := by
  rcases hprof with ⟨q, hq, ε, hp⟩ | ⟨ε, hp⟩ | hp
  · have hqp : q.Prime := prime_of_mem_hudsonOddPrimes hq
    have hfq : f q = ε := by rw [hp q hqp, ite_eq_left rfl]
    have hε : ε = 1 ∨ ε = -1 := hfq ▸ hpm q (Nat.one_le_of_lt hqp.one_lt)
    rw [eq_hudsonOddPrime_of_prime_vals hf hp]
    exact ⟨exists_triple_hudsonOddPrime hq hε, not_exists_quadruple_hudsonOddPrime hq ε⟩
  · have hf2 : f 2 = ε := by rw [hp 2 Nat.prime_two, ite_eq_left rfl]
    have hε : ε = 1 ∨ ε = -1 := hf2 ▸ hpm 2 (by decide)
    rw [eq_hudsonModFour_of_prime_vals hf hp]
    exact ⟨exists_triple_hudsonModFour hε, not_exists_quadruple_hudsonModFour ε⟩
  · have hfeq : f = hudsonDyadic (R := R) := eq_hudsonDyadic_of_prime_vals hf hp
    rw [hfeq]
    exact ⟨exists_triple_hudsonDyadic, not_exists_quadruple_hudsonDyadic⟩
/-- Predicate form of `length_three_of_hudson_profile`. -/
theorem hasMaxSignRunThree_of_hudsonProfile {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hprof : IsHudsonPrimeProfile f) : HasMaxSignRunThree f := by
  rcases hprof with ⟨q, hq, ε, hε, hp⟩ | ⟨ε, hε, hp⟩ | hp
  · rw [eq_hudsonOddPrime_of_prime_vals hf hp]
    exact ⟨exists_triple_hudsonOddPrime hq hε, not_exists_quadruple_hudsonOddPrime hq ε⟩
  · rw [eq_hudsonModFour_of_prime_vals hf hp]
    exact ⟨exists_triple_hudsonModFour hε, not_exists_quadruple_hudsonModFour ε⟩
  · have hfeq : f = hudsonDyadic (R := R) := eq_hudsonDyadic_of_prime_vals hf hp
    rw [hfeq]
    exact ⟨exists_triple_hudsonDyadic, not_exists_quadruple_hudsonDyadic⟩
/-- Closed integer realization of `HasConsecutiveOnes 3` for `hudsonOddPrime 5 1`. -/
theorem hudsonFivePlus_hasConsecutiveOnes : HasConsecutiveOnes 3 (hudsonOddPrime 5 (1 : ℤ)) :=
  ⟨3, triple_hudsonOddPrime_five_one⟩
/-- Closed integer realization of `HasConsecutiveOnes 3` for `hudsonOddPrime 7 (-1)`. -/
theorem hudsonSevenMinus_hasConsecutiveOnes : HasConsecutiveOnes 3 (hudsonOddPrime 7 (-1 : ℤ)) :=
  ⟨20, triple_hudsonOddPrime_seven_neg_one⟩
/-- Closed integer realization of `HasMaxSignRunThree` for `hudsonOddPrime 5 1`. -/
theorem hudsonFivePlus_hasMaxSignRunThree : HasMaxSignRunThree (hudsonOddPrime 5 (1 : ℤ)) :=
  ⟨⟨3, triple_hudsonOddPrime_five_one⟩, not_exists_quadruple_hudsonOddPrime (by decide) 1⟩
/-- Closed integer realization of `HasMaxSignRunThree` for `hudsonOddPrime 7 (-1)`. -/
theorem hudsonSevenMinus_hasMaxSignRunThree : HasMaxSignRunThree (hudsonOddPrime 7 (-1 : ℤ)) :=
  ⟨⟨20, triple_hudsonOddPrime_seven_neg_one⟩,
    not_exists_quadruple_hudsonOddPrime (by decide) (-1)⟩
/-- Closed integer realization of `IsHudsonOddBranch` for `hudsonOddPrime 5 1`. -/
theorem hudsonFivePlus_isHudsonOddBranch : IsHudsonOddBranch (hudsonOddPrime 5 (1 : ℤ)) :=
  ⟨5, by decide, 1, Or.inl rfl, hudsonOddPrime_apply_prime 5 1⟩
/-- Closed integer realization of `IsHudsonOddBranch` for `hudsonOddPrime 7 (-1)`. -/
theorem hudsonSevenMinus_isHudsonOddBranch : IsHudsonOddBranch (hudsonOddPrime 7 (-1 : ℤ)) :=
  ⟨7, by decide, -1, Or.inr rfl, hudsonOddPrime_apply_prime 7 (-1)⟩
/-- Closed integer realization of `IsHudsonModFourBranch` for `hudsonModFour 1`. -/
theorem hudsonFourPlus_isHudsonModFourBranch : IsHudsonModFourBranch (hudsonModFour (1 : ℤ)) :=
  ⟨1, Or.inl rfl, hudsonModFour_apply_prime 1⟩
/-- Closed integer realization of `IsHudsonModFourBranch` for `hudsonModFour (-1)`. -/
theorem hudsonFourMinus_isHudsonModFourBranch : IsHudsonModFourBranch (hudsonModFour (-1 : ℤ)) :=
  ⟨-1, Or.inr rfl, hudsonModFour_apply_prime (-1)⟩
/-- Closed integer realization of `IsHudsonDyadicBranch` for `hudsonDyadic` over `ℤ`. -/
theorem hudsonDyadicInt_isHudsonDyadicBranch :
    IsHudsonDyadicBranch (hudsonDyadic : ArithmeticFunction ℤ) := hudsonDyadic_apply_prime
/-- Closed rational realization of `IsHudsonDyadicBranch` for `hudsonDyadic` over `ℚ`. -/
theorem hudsonDyadicRat_isHudsonDyadicBranch :
    IsHudsonDyadicBranch (hudsonDyadic : ArithmeticFunction ℚ) := hudsonDyadic_apply_prime
/-- Closed integer realization of `IsHudsonPrimeProfile` for `hudsonOddPrime 5 1`. -/
theorem hudsonFivePlus_isHudsonPrimeProfile : IsHudsonPrimeProfile (hudsonOddPrime 5 (1 : ℤ)) :=
  Or.inl hudsonFivePlus_isHudsonOddBranch
/-- Closed integer realization of `IsHudsonPrimeProfile` for `hudsonModFour 1`. -/
theorem hudsonFourPlus_isHudsonPrimeProfile : IsHudsonPrimeProfile (hudsonModFour (1 : ℤ)) :=
  Or.inr (Or.inl hudsonFourPlus_isHudsonModFourBranch)
end QuadrupleOmissionAndConverse

/-! ### 6. Mutual exclusivity of the `3` branches and distinctness of all `13` profiles -/

section ExclusivityAndDistinctness
private lemma sep_om1 {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} {q : ℕ} {ε ε' : R} (p : ℕ)
    (hodd : ∀ r : ℕ, r.Prime → f r = if r = q then ε else (jacobiSym (r : ℤ) q : R))
    (hmod : ∀ r : ℕ, r.Prime → f r = if r = 2 then ε' else (ZMod.χ₄ (r : ZMod 4) : R))
    (hp : p.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2)
    (hj : jacobiSym (p : ℤ) q = 1) (hc : p % 4 = 3) : False := by
  have h1 := hodd p hp
  have h2 := hmod p hp
  rw [ite_eq_right hpq, hj, Int.cast_one] at h1
  rw [ite_eq_right hp2, ZMod.χ₄_nat_three_mod_four hc, Int.cast_neg, Int.cast_one] at h2
  exact one_ne_neg_one_of_neZero_two (h1.symm.trans h2)
private lemma sep_om2 {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} {q : ℕ} {ε ε' : R} (p : ℕ)
    (hodd : ∀ r : ℕ, r.Prime → f r = if r = q then ε else (jacobiSym (r : ℤ) q : R))
    (hmod : ∀ r : ℕ, r.Prime → f r = if r = 2 then ε' else (ZMod.χ₄ (r : ZMod 4) : R))
    (hp : p.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2)
    (hj : jacobiSym (p : ℤ) q = -1) (hc : p % 4 = 1) : False := by
  have h1 := hodd p hp
  have h2 := hmod p hp
  rw [ite_eq_right hpq, hj, Int.cast_neg, Int.cast_one] at h1
  rw [ite_eq_right hp2, ZMod.χ₄_nat_one_mod_four hc, Int.cast_one] at h2
  exact neg_one_ne_one_of_neZero_two (h1.symm.trans h2)
private lemma sep_odd_dyadic {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} {q : ℕ} {ε : R} (p : ℕ)
    (hodd : ∀ r : ℕ, r.Prime → f r = if r = q then ε else (jacobiSym (r : ℤ) q : R))
    (hdy : ∀ r : ℕ, r.Prime → f r = if r = 2 then -1 else 1)
    (hp : p.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hj : jacobiSym (p : ℤ) q = -1) : False := by
  have h1 := hodd p hp
  have h2 := hdy p hp
  rw [ite_eq_right hpq, hj, Int.cast_neg, Int.cast_one] at h1
  rw [ite_eq_right hp2] at h2
  exact neg_one_ne_one_of_neZero_two (h1.symm.trans h2)
/-- `IsHudsonOddBranch` and `IsHudsonModFourBranch` are disjoint (separated on `{3, 5, 11}`). -/
theorem disjoint_oddBranch_modFourBranch {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} : ¬ (IsHudsonOddBranch f ∧ IsHudsonModFourBranch f) := by
  rintro ⟨⟨q, hq, ε, _, hodd⟩, ⟨ε', _, hmod⟩⟩
  fin_cases hq
  · exact sep_om1 11 hodd hmod (by decide) (by decide) (by decide) (by norm_num) (by decide)
  · exact sep_om2 5 hodd hmod (by decide) (by decide) (by decide) (by norm_num) (by decide)
  · exact sep_om1 3 hodd hmod (by decide) (by decide) (by decide) (by norm_num) (by decide)
  · exact sep_om1 3 hodd hmod (by decide) (by decide) (by decide) (by norm_num) (by decide)
  · exact sep_om2 5 hodd hmod (by decide) (by decide) (by decide) (by norm_num) (by decide)
/-- `IsHudsonOddBranch` and `IsHudsonDyadicBranch` are disjoint (separated on `{3, 5, 7}`). -/
theorem disjoint_oddBranch_dyadicBranch {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} : ¬ (IsHudsonOddBranch f ∧ IsHudsonDyadicBranch f) := by
  rintro ⟨⟨q, hq, ε, _, hodd⟩, hdy⟩
  fin_cases hq
  · exact sep_odd_dyadic 3 hodd hdy (by decide) (by decide) (by decide) (by norm_num)
  · exact sep_odd_dyadic 3 hodd hdy (by decide) (by decide) (by decide) (by norm_num)
  · exact sep_odd_dyadic 7 hodd hdy (by decide) (by decide) (by decide) (by norm_num)
  · exact sep_odd_dyadic 5 hodd hdy (by decide) (by decide) (by decide) (by norm_num)
  · exact sep_odd_dyadic 3 hodd hdy (by decide) (by decide) (by decide) (by norm_num)
/-- `IsHudsonModFourBranch` and `IsHudsonDyadicBranch` are disjoint (separated at `p = 3`). -/
theorem disjoint_modFourBranch_dyadicBranch {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} : ¬ (IsHudsonModFourBranch f ∧ IsHudsonDyadicBranch f) := by
  rintro ⟨⟨ε, _, hmod⟩, hdy⟩
  have h1 := hmod 3 (by decide : Nat.Prime 3)
  have h2 := hdy 3 (by decide : Nat.Prime 3)
  rw [ite_eq_right (by decide : (3 : ℕ) ≠ 2),
    ZMod.χ₄_nat_three_mod_four (by decide), Int.cast_neg, Int.cast_one] at h1
  rw [ite_eq_right (by decide : (3 : ℕ) ≠ 2)] at h2
  exact neg_one_ne_one_of_neZero_two (h1.symm.trans h2)
/-- Strict pairwise mutual exclusivity of all three branches of Hudson's prime-value profile. -/
theorem hudson_branches_mutually_exclusive {R : Type*} [CommRing R] [NeZero (2 : R)]
    (f : ArithmeticFunction R) :
    ¬ (IsHudsonOddBranch f ∧ IsHudsonModFourBranch f) ∧
      ¬ (IsHudsonOddBranch f ∧ IsHudsonDyadicBranch f) ∧
      ¬ (IsHudsonModFourBranch f ∧ IsHudsonDyadicBranch f) :=
  ⟨disjoint_oddBranch_modFourBranch,
    disjoint_oddBranch_dyadicBranch,
    disjoint_modFourBranch_dyadicBranch⟩
private lemma odd_conductor_ne_of_lt {R : Type*} [CommRing R] [NeZero (2 : R)]
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ ({5, 7, 11, 13, 53} : Finset ℕ))
    (hq₂ : q₂ ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) (hlt : q₁ < q₂) (ε₁ ε₂ : R) :
    hudsonOddPrime q₁ ε₁ ≠ hudsonOddPrime q₂ ε₂ := by
  intro heq
  have sep : ∀ (p : ℕ), p.Prime → p ≠ q₁ → p ≠ q₂ →
      jacobiSym (p : ℤ) q₁ = 1 → jacobiSym (p : ℤ) q₂ = -1 → False := by
    intro p hp hp1 hp2 hj1 hj2
    have h := DFunLike.congr_fun heq p
    rw [hudsonOddPrime_apply_prime_of_ne q₁ ε₁ hp hp1,
      hudsonOddPrime_apply_prime_of_ne q₂ ε₂ hp hp2,
      hj1, hj2, Int.cast_one, Int.cast_neg, Int.cast_one] at h
    exact one_ne_neg_one_of_neZero_two h
  have sep' : ∀ (p : ℕ), p.Prime → p ≠ q₁ → p ≠ q₂ →
      jacobiSym (p : ℤ) q₁ = -1 → jacobiSym (p : ℤ) q₂ = 1 → False := by
    intro p hp hp1 hp2 hj1 hj2
    have h := DFunLike.congr_fun heq p
    rw [hudsonOddPrime_apply_prime_of_ne q₁ ε₁ hp hp1,
      hudsonOddPrime_apply_prime_of_ne q₂ ε₂ hp hp2,
      hj1, hj2, Int.cast_neg, Int.cast_one] at h
    exact neg_one_ne_one_of_neZero_two h
  fin_cases hq₁
  · fin_cases hq₂
    · exact absurd hlt (by decide)
    · exact sep' 2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    · exact sep' 3 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    · exact sep' 3 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    · exact sep' 7 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · fin_cases hq₂
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact sep 2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    · exact sep 2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    · exact sep 2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · fin_cases hq₂
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact sep' 17 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    · exact sep 3 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · fin_cases hq₂
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact sep 3 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · fin_cases hq₂
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
private lemma odd_conductor_eq_of_eq_on_primes {R : Type*} [CommRing R] [NeZero (2 : R)]
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ ({5, 7, 11, 13, 53} : Finset ℕ))
    (hq₂ : q₂ ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) (ε₁ ε₂ : R)
    (heq : hudsonOddPrime q₁ ε₁ = hudsonOddPrime q₂ ε₂) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | h_eq | hgt
  · exact False.elim (odd_conductor_ne_of_lt hq₁ hq₂ hlt ε₁ ε₂ heq)
  · exact h_eq
  · exact False.elim (odd_conductor_ne_of_lt hq₂ hq₁ hgt ε₂ ε₁ heq.symm)
/-- Parameter injectivity of `hudsonOddPrime` on `q ∈ {5, 7, 11, 13, 53}` and arbitrary `ε : R`. -/
theorem hudsonOddPrime_inj_on_params {R : Type*} [CommRing R] [NeZero (2 : R)]
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ ({5, 7, 11, 13, 53} : Finset ℕ))
    (hq₂ : q₂ ∈ ({5, 7, 11, 13, 53} : Finset ℕ)) {ε₁ ε₂ : R}
    (heq : hudsonOddPrime q₁ ε₁ = hudsonOddPrime q₂ ε₂) : q₁ = q₂ ∧ ε₁ = ε₂ := by
  have hq : q₁ = q₂ := odd_conductor_eq_of_eq_on_primes hq₁ hq₂ ε₁ ε₂ heq
  subst hq
  refine ⟨rfl, ?_⟩
  have hqp : q₁.Prime := prime_of_mem_hudsonOddPrimes hq₁
  have hc := DFunLike.congr_fun heq q₁
  rw [hudsonOddPrime_apply_self hqp ε₁, hudsonOddPrime_apply_self hqp ε₂] at hc
  exact hc
/-- Parameter injectivity of `hudsonModFour` evaluated at `p = 2`. -/
theorem hudsonModFour_injective {R : Type*} [CommRing R] :
    Function.Injective (hudsonModFour (R := R)) := by
  intro ε₁ ε₂ heq
  have hc := DFunLike.congr_fun heq 2
  rw [hudsonModFour_apply_two ε₁, hudsonModFour_apply_two ε₂] at hc
  exact hc
/-- Indexing map sending `0, 1, 2, 3, 4` to the five odd Hudson conductors `5, 7, 11, 13, 53`. -/
def oddConductorAt : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | _ => 53
private lemma oddConductorAt_mem {k : ℕ} (hk : k < 5) :
    oddConductorAt k ∈ ({5, 7, 11, 13, 53} : Finset ℕ) := by
  interval_cases k
  · decide
  · decide
  · decide
  · decide
  · decide
private lemma oddConductorAt_inj :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5, oddConductorAt a = oddConductorAt b → a = b := by
  decide
/-- Explicit `Fin 13`-indexed enumeration of all thirteen Hudson prime-modified real characters. -/
def hudsonThirteen {R : Type*} [CommRing R] (i : Fin 13) : ArithmeticFunction R :=
  if i.val < 10 then
    hudsonOddPrime (oddConductorAt (i.val / 2)) (if i.val % 2 = 0 then 1 else -1)
  else if i.val = 10 then hudsonModFour 1
  else if i.val = 11 then hudsonModFour (-1)
  else hudsonDyadic
/-- Every member `hudsonThirteen i` (`i : Fin 13`) is completely multiplicative. -/
theorem hudsonThirteen_completelyMult {R : Type*} [CommRing R] (i : Fin 13) :
    (hudsonThirteen (R := R) i).IsCompletelyMultiplicative := by
  dsimp [hudsonThirteen]
  split_ifs
  · exact hudsonOddPrime_completelyMult _ _
  · exact hudsonOddPrime_completelyMult _ _
  · exact hudsonModFour_completelyMult 1
  · exact hudsonModFour_completelyMult (-1)
  · exact hudsonDyadic_completelyMult
private lemma isHudsonOddBranch_hudsonThirteen_of_lt_ten {R : Type*} [CommRing R] {i : Fin 13}
    (hi : i.val < 10) : IsHudsonOddBranch (hudsonThirteen (R := R) i) := by
  have heq : hudsonThirteen (R := R) i =
      hudsonOddPrime (oddConductorAt (i.val / 2)) (if i.val % 2 = 0 then 1 else -1) := by
    unfold hudsonThirteen
    exact ite_eq_left hi
  rw [heq]
  have hmem := oddConductorAt_mem (by omega : i.val / 2 < 5)
  by_cases hpar : i.val % 2 = 0
  · rw [ite_eq_left hpar]
    exact ⟨_, hmem, 1, Or.inl rfl, hudsonOddPrime_apply_prime _ 1⟩
  · rw [ite_eq_right hpar]
    exact ⟨_, hmem, -1, Or.inr rfl, hudsonOddPrime_apply_prime _ (-1)⟩
/-- Every member `hudsonThirteen i` (`i : Fin 13`) satisfies `IsHudsonPrimeProfile`. -/
theorem isHudsonPrimeProfile_hudsonThirteen {R : Type*} [CommRing R] (i : Fin 13) :
    IsHudsonPrimeProfile (hudsonThirteen (R := R) i) := by
  by_cases hi10 : i.val < 10
  · exact Or.inl (isHudsonOddBranch_hudsonThirteen_of_lt_ten hi10)
  · dsimp [hudsonThirteen]
    rw [ite_eq_right hi10]
    by_cases h10 : i.val = 10
    · rw [ite_eq_left h10]
      exact Or.inr (Or.inl ⟨1, Or.inl rfl, hudsonModFour_apply_prime 1⟩)
    · rw [ite_eq_right h10]
      by_cases h11 : i.val = 11
      · rw [ite_eq_left h11]
        exact Or.inr (Or.inl ⟨-1, Or.inr rfl, hudsonModFour_apply_prime (-1)⟩)
      · rw [ite_eq_right h11]
        exact Or.inr (Or.inr hudsonDyadic_apply_prime)
private lemma hudsonThirteen_ne_of_lt_ten_of_ge_ten {R : Type*} [CommRing R] [NeZero (2 : R)]
    {i j : Fin 13} (hi : i.val < 10) (hj : 10 ≤ j.val) :
    hudsonThirteen (R := R) i ≠ hudsonThirteen j := by
  intro hij
  have hbi := isHudsonOddBranch_hudsonThirteen_of_lt_ten (R := R) hi
  rw [hij] at hbi
  rcases j with ⟨jv, hjv⟩
  dsimp at hj
  interval_cases jv
  · exact disjoint_oddBranch_modFourBranch
      ⟨hbi, ⟨1, Or.inl rfl, hudsonModFour_apply_prime 1⟩⟩
  · exact disjoint_oddBranch_modFourBranch
      ⟨hbi, ⟨-1, Or.inr rfl, hudsonModFour_apply_prime (-1)⟩⟩
  · exact disjoint_oddBranch_dyadicBranch ⟨hbi, hudsonDyadic_apply_prime⟩
/-- All thirteen Hudson functions `hudsonThirteen : Fin 13 → ArithmeticFunction R` are pairwise
distinct over any commutative ring `R` satisfying `NeZero (2 : R)`. -/
theorem hudsonThirteen_injective {R : Type*} [CommRing R] [NeZero (2 : R)] :
    Function.Injective (hudsonThirteen (R := R)) := by
  intro i j hij
  by_cases hi10 : i.val < 10
  · by_cases hj10 : j.val < 10
    · have unfold_lt : ∀ {u : Fin 13}, u.val < 10 → hudsonThirteen (R := R) u =
          hudsonOddPrime (oddConductorAt (u.val / 2)) (if u.val % 2 = 0 then 1 else -1) := by
        intro u hu
        unfold hudsonThirteen
        exact ite_eq_left hu
      rw [unfold_lt hi10, unfold_lt hj10] at hij
      obtain ⟨hq, hε⟩ := hudsonOddPrime_inj_on_params
        (oddConductorAt_mem (by omega)) (oddConductorAt_mem (by omega)) hij
      have hdiv : i.val / 2 = j.val / 2 := oddConductorAt_inj
        _ (Finset.mem_range.mpr (by omega)) _ (Finset.mem_range.mpr (by omega)) hq
      have hmod : i.val % 2 = j.val % 2 := by
        by_cases hpi : i.val % 2 = 0
        · by_cases hpj : j.val % 2 = 0
          · omega
          · rw [ite_eq_left hpi, ite_eq_right hpj] at hε
            exact False.elim (one_ne_neg_one_of_neZero_two hε)
        · by_cases hpj : j.val % 2 = 0
          · rw [ite_eq_right hpi, ite_eq_left hpj] at hε
            exact False.elim (neg_one_ne_one_of_neZero_two hε)
          · omega
      exact Fin.ext (by omega)
    · exact False.elim (hudsonThirteen_ne_of_lt_ten_of_ge_ten hi10 (Nat.le_of_not_lt hj10) hij)
  · by_cases hj10 : j.val < 10
    · exact False.elim
        (hudsonThirteen_ne_of_lt_ten_of_ge_ten hj10 (Nat.le_of_not_lt hi10) hij.symm)
    · have mod4_ne_dy : ∀ (ε : R), ε = 1 ∨ ε = -1 → hudsonModFour ε ≠ hudsonDyadic := by
        intro ε hε heq
        have hdy : IsHudsonDyadicBranch (hudsonModFour ε) := by
          rw [heq]
          exact hudsonDyadic_apply_prime
        exact disjoint_modFourBranch_dyadicBranch
          ⟨⟨ε, hε, hudsonModFour_apply_prime ε⟩, hdy⟩
      have hge_i : 10 ≤ i.val := Nat.le_of_not_lt hi10
      have hge_j : 10 ≤ j.val := Nat.le_of_not_lt hj10
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      dsimp at hge_i hge_j
      interval_cases iv
      · interval_cases jv
        · rfl
        · exact False.elim (one_ne_neg_one_of_neZero_two (hudsonModFour_injective hij))
        · exact False.elim (mod4_ne_dy 1 (Or.inl rfl) hij)
      · interval_cases jv
        · exact False.elim (neg_one_ne_one_of_neZero_two (hudsonModFour_injective hij))
        · rfl
        · exact False.elim (mod4_ne_dy (-1) (Or.inr rfl) hij)
      · interval_cases jv
        · exact False.elim (mod4_ne_dy 1 (Or.inl rfl) hij.symm)
        · exact False.elim (mod4_ne_dy (-1) (Or.inr rfl) hij.symm)
        · rfl
/-- Exact enumeration equivalence with `hudsonThirteen`. -/
theorem exists_eq_hudsonThirteen_iff {R : Type*} [CommRing R] {f : ArithmeticFunction R} :
    (f.IsCompletelyMultiplicative ∧ IsHudsonPrimeProfile f) ↔
      ∃ i : Fin 13, f = hudsonThirteen i := by
  have mk_odd : ∀ (k : ℕ) (hk : k < 5) {ε : R}, (ε = 1 ∨ ε = -1) →
      ∃ i : Fin 13, hudsonOddPrime (oddConductorAt k) ε = hudsonThirteen i := by
    intro k hk ε hε
    rcases hε with rfl | rfl
    · refine ⟨⟨2 * k, by omega⟩, ?_⟩
      unfold hudsonThirteen
      have hd : (2 * k) / 2 = k := by omega
      rw [ite_eq_left (by omega : 2 * k < 10), ite_eq_left (by omega : (2 * k) % 2 = 0)]
      dsimp
      rw [hd]
    · refine ⟨⟨2 * k + 1, by omega⟩, ?_⟩
      unfold hudsonThirteen
      have hd : (2 * k + 1) / 2 = k := by omega
      rw [ite_eq_left (by omega : 2 * k + 1 < 10),
        ite_eq_right (by omega : ¬ (2 * k + 1) % 2 = 0)]
      dsimp
      rw [hd]
  refine ⟨fun ⟨hf, hprof⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸
    ⟨hudsonThirteen_completelyMult i, isHudsonPrimeProfile_hudsonThirteen i⟩⟩
  rcases hprof with ⟨q, hq, ε, hε, hp⟩ | ⟨ε, hε, hp⟩ | hp
  · rw [eq_hudsonOddPrime_of_prime_vals hf hp]
    fin_cases hq
    · exact mk_odd 0 (by decide) hε
    · exact mk_odd 1 (by decide) hε
    · exact mk_odd 2 (by decide) hε
    · exact mk_odd 3 (by decide) hε
    · exact mk_odd 4 (by decide) hε
  · rw [eq_hudsonModFour_of_prime_vals hf hp]
    rcases hε with rfl | rfl
    · exact ⟨⟨10, by decide⟩, rfl⟩
    · exact ⟨⟨11, by decide⟩, rfl⟩
  · exact ⟨⟨12, by decide⟩, eq_hudsonDyadic_of_prime_vals hf hp⟩
end ExclusivityAndDistinctness

/-! ### 7. Hildebrand `4`-point run-indicator identity and `HudsonProfileSpec` -/

section HildebrandAndSpec
/-- Elementary symmetric `k`-point local correlation sum of `f` over `{n + 1, ..., n + 4}`. -/
def corrSum4 {R : Type*} [CommRing R] (f : ArithmeticFunction R) (k n : ℕ) : R :=
  ∑ s ∈ (Finset.Icc 1 4).powersetCard k, ∏ j ∈ s, f (n + j)
/-- Definitional unfolding of `corrSum4`. -/
theorem corrSum4_def {R : Type*} [CommRing R] (f : ArithmeticFunction R) (k n : ℕ) :
    corrSum4 f k n = ∑ s ∈ (Finset.Icc 1 4).powersetCard k, ∏ j ∈ s, f (n + j) := rfl
/-- At `k = 0`, `corrSum4 f 0 n = 1`. -/
@[scoped simp]
theorem corrSum4_zero {R : Type*} [CommRing R] (f : ArithmeticFunction R) (n : ℕ) :
    corrSum4 f 0 n = 1 := by
  rw [corrSum4_def, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
/-- Explicit `1`-point correlation expansion of `corrSum4 f 1 n`. -/
theorem corrSum4_one {R : Type*} [CommRing R] (f : ArithmeticFunction R) (n : ℕ) :
    corrSum4 f 1 n = f (n + 1) + f (n + 2) + f (n + 3) + f (n + 4) := by
  have hcard : (Finset.Icc (1 : ℕ) 4).powersetCard 1 = {{1}, {2}, {3}, {4}} := by decide
  rw [corrSum4_def, hcard]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Finset.prod_singleton]
  ring
/-- Explicit `2`-point symmetric correlation expansion of `corrSum4 f 2 n`. -/
theorem corrSum4_two {R : Type*} [CommRing R] (f : ArithmeticFunction R) (n : ℕ) :
    corrSum4 f 2 n =
      f (n + 1) * f (n + 2) + f (n + 1) * f (n + 3) + f (n + 1) * f (n + 4) +
        f (n + 2) * f (n + 3) + f (n + 2) * f (n + 4) + f (n + 3) * f (n + 4) := by
  have hcard : (Finset.Icc (1 : ℕ) 4).powersetCard 2 =
      {{1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} := by decide
  rw [corrSum4_def, hcard]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_pair (by decide)]
  ring
/-- Explicit `3`-point symmetric correlation expansion of `corrSum4 f 3 n`. -/
theorem corrSum4_three {R : Type*} [CommRing R] (f : ArithmeticFunction R) (n : ℕ) :
    corrSum4 f 3 n =
      f (n + 1) * f (n + 2) * f (n + 3) + f (n + 1) * f (n + 2) * f (n + 4) +
        f (n + 1) * f (n + 3) * f (n + 4) + f (n + 2) * f (n + 3) * f (n + 4) := by
  have hcard : (Finset.Icc (1 : ℕ) 4).powersetCard 3 =
      {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}} := by decide
  rw [corrSum4_def, hcard]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring
/-- Explicit `4`-point product expansion of `corrSum4 f 4 n`. -/
theorem corrSum4_four {R : Type*} [CommRing R] (f : ArithmeticFunction R) (n : ℕ) :
    corrSum4 f 4 n = f (n + 1) * f (n + 2) * f (n + 3) * f (n + 4) := by
  have hcard : (Finset.Icc (1 : ℕ) 4).powersetCard 4 = {{1, 2, 3, 4}} := by decide
  rw [corrSum4_def, hcard, Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  ring
/-- Unfolding `∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))` into the four-factor ring product. -/
theorem prod_one_add_Icc_four_eq_mul {R : Type*} [CommRing R] (f : ArithmeticFunction R) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) =
      (1 + f (n + 1)) * (1 + f (n + 2)) * (1 + f (n + 3)) * (1 + f (n + 4)) := by
  have hicc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hicc]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  ring
/-- Hildebrand's `4`-point run-indicator correlation expansion into `corrSum4`. -/
theorem prod_one_add_Icc_four_eq_sum_corrSum4 {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) =
      1 + corrSum4 f 1 n + corrSum4 f 2 n + corrSum4 f 3 n + corrSum4 f 4 n := by
  rw [prod_one_add_Icc_four_eq_mul, corrSum4_one, corrSum4_two, corrSum4_three, corrSum4_four]
  ring
/-- Expanded `15`-term symmetric `1`-, `2`-, `3`-, `4`-point correlation identity. -/
theorem prod_one_add_Icc_four_expand {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) =
      1 + (f (n + 1) + f (n + 2) + f (n + 3) + f (n + 4)) +
        (f (n + 1) * f (n + 2) + f (n + 1) * f (n + 3) + f (n + 1) * f (n + 4) +
          f (n + 2) * f (n + 3) + f (n + 2) * f (n + 4) + f (n + 3) * f (n + 4)) +
        (f (n + 1) * f (n + 2) * f (n + 3) + f (n + 1) * f (n + 2) * f (n + 4) +
          f (n + 1) * f (n + 3) * f (n + 4) + f (n + 2) * f (n + 3) * f (n + 4)) +
        f (n + 1) * f (n + 2) * f (n + 3) * f (n + 4) := by
  rw [prod_one_add_Icc_four_eq_mul]
  ring
/-- If `f (n + j) = 1` on `Icc 1 4`, then `∏ j ∈ Finset.Icc 1 4, (1 + f (n + j)) = 16`. -/
theorem prod_one_add_four_eq_sixteen {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} {n : ℕ} (h : ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) :
    (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) = 16 := by
  rw [prod_one_add_Icc_four_eq_mul,
    h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  norm_num
/-- For `±1`-valued `f` on `Icc 1 4`, if not all four values equal `1`, the product vanishes. -/
theorem prod_one_add_four_eq_zero {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} {n : ℕ}
    (hpm : ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1 ∨ f (n + j) = -1)
    (hnot : ¬ ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) :
    (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) = 0 := by
  push Not at hnot
  obtain ⟨j, hj, hne⟩ := hnot
  have hneg : f (n + j) = -1 := eq_neg_one_of_pm_one_of_ne_one (hpm j hj) hne
  refine Finset.prod_eq_zero hj ?_
  rw [hneg, add_neg_cancel]
/-- Exact Hildebrand `4`-point `+1`-run indicator equivalence under `NeZero (16 : R)`. -/
theorem forall_eq_one_four_iff_prod_sixteen {R : Type*} [CommRing R] [NeZero (16 : R)]
    {f : ArithmeticFunction R} {n : ℕ}
    (hpm : ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1 ∨ f (n + j) = -1) :
    (∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) ↔
      (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) = 16 := by
  refine ⟨prod_one_add_four_eq_sixteen, fun h16 ↦ ?_⟩
  by_contra hnot
  have h0 := prod_one_add_four_eq_zero hpm hnot
  exact NeZero.ne (16 : R) (h16.symm.trans h0)
/-- Exact Hildebrand `4`-point avoidance equivalence under `NeZero (16 : R)`. -/
theorem not_forall_eq_one_four_iff_prod_zero {R : Type*} [CommRing R] [NeZero (16 : R)]
    {f : ArithmeticFunction R} {n : ℕ}
    (hpm : ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1 ∨ f (n + j) = -1) :
    (¬ ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) ↔
      (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) = 0 := by
  refine ⟨prod_one_add_four_eq_zero hpm, fun h0 hall ↦ ?_⟩
  have h16 := prod_one_add_four_eq_sixteen hall
  exact NeZero.ne (16 : R) (h16.symm.trans h0)
/-- Domain specialization of Hildebrand's `4`-point run-indicator equivalences. -/
theorem hildebrand_four_point_indicator
    {R : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} {n : ℕ}
    (hpm : ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1 ∨ f (n + j) = -1) :
    ((∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) ↔
        (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) = 16) ∧
      ((¬ ∀ j ∈ Finset.Icc 1 4, f (n + j) = 1) ↔
        (∏ j ∈ Finset.Icc 1 4, (1 + f (n + j))) = 0) := by
  have h16_eq : ((2 : R) ^ 4) = (16 : R) := by norm_num
  have h16 : NeZero (16 : R) := ⟨h16_eq ▸ pow_ne_zero 4 (NeZero.ne (2 : R))⟩
  exact ⟨forall_eq_one_four_iff_prod_sixteen hpm,
    not_forall_eq_one_four_iff_prod_zero hpm⟩
/-- Pointwise correlation cancellation law for all thirteen Hudson functions. -/
theorem sum_corrSum4_hudsonThirteen {R : Type*} [CommRing R] (i : Fin 13) (n : ℕ) :
    corrSum4 (hudsonThirteen (R := R) i) 1 n + corrSum4 (hudsonThirteen (R := R) i) 2 n +
      corrSum4 (hudsonThirteen (R := R) i) 3 n + corrSum4 (hudsonThirteen (R := R) i) 4 n = -1 := by
  have hex : ∃ j ∈ Finset.Icc 1 4, hudsonThirteen (R := R) i (n + j) = -1 := by
    dsimp [hudsonThirteen]
    split_ifs with h10
    · exact exists_neg_one_four_hudsonOddPrime (oddConductorAt_mem (by omega)) 1 n
    · exact exists_neg_one_four_hudsonOddPrime (oddConductorAt_mem (by omega)) (-1) n
    · exact exists_neg_one_four_hudsonModFour 1 n
    · exact exists_neg_one_four_hudsonModFour (-1) n
    · exact exists_neg_one_four_hudsonDyadic n
  obtain ⟨j, hj, hneg⟩ := hex
  have hprod0 : (∏ k ∈ Finset.Icc 1 4, (1 + hudsonThirteen (R := R) i (n + k))) = 0 := by
    refine Finset.prod_eq_zero hj ?_
    rw [hneg, add_neg_cancel]
  rw [prod_one_add_Icc_four_eq_sum_corrSum4] at hprod0
  linear_combination hprod0
/-- Pure-data specification record for a prime-modified Hudson character profile. -/
structure HudsonProfileSpec where
  /-- Underlying character modulus (`5, 7, 11, 13, 53`, `4`, or `2` for the dyadic character). -/
  conductor : ℕ
  /-- Prime at which the underlying real character is modified (`q` or `2`). -/
  ramifiedPrime : ℕ
  /-- Sign (`1` or `-1`) assigned to `ramifiedPrime`. -/
  ramifiedSign : ℤ
  /-- Starting index `n` such that the profile takes `+1` at `n + 1, n + 2, n + 3`. -/
  tripleStart : ℕ
/-- Extensionality for `HudsonProfileSpec`. -/
theorem HudsonProfileSpec.ext {S₁ S₂ : HudsonProfileSpec}
    (hc : S₁.conductor = S₂.conductor) (hp : S₁.ramifiedPrime = S₂.ramifiedPrime)
    (hs : S₁.ramifiedSign = S₂.ramifiedSign) (ht : S₁.tripleStart = S₂.tripleStart) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
/-- Extensionality equivalence for `HudsonProfileSpec`. -/
theorem HudsonProfileSpec.ext_iff {S₁ S₂ : HudsonProfileSpec} :
    S₁ = S₂ ↔ S₁.conductor = S₂.conductor ∧ S₁.ramifiedPrime = S₂.ramifiedPrime ∧
      S₁.ramifiedSign = S₂.ramifiedSign ∧ S₁.tripleStart = S₂.tripleStart :=
  ⟨fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _ h, congrArg _ h⟩,
    fun ⟨hc, hp, hs, ht⟩ ↦ HudsonProfileSpec.ext hc hp hs ht⟩
/-- Arithmetic function over `R` realized by `S : HudsonProfileSpec`. -/
def HudsonProfileSpec.eval {R : Type*} [CommRing R] (S : HudsonProfileSpec) :
    ArithmeticFunction R :=
  if S.conductor = 2 then hudsonDyadic
  else if S.conductor = 4 then hudsonModFour (S.ramifiedSign : R)
  else hudsonOddPrime S.conductor (S.ramifiedSign : R)
/-- Validity predicate certifying that `S : HudsonProfileSpec` encodes a Hudson profile. -/
def HudsonProfileSpec.IsAdmissible (S : HudsonProfileSpec) : Prop :=
  ((S.conductor ∈ ({5, 7, 11, 13, 53} : Finset ℕ) ∧ S.ramifiedPrime = S.conductor ∧
        (S.ramifiedSign = 1 ∨ S.ramifiedSign = -1)) ∨
      (S.conductor = 4 ∧ S.ramifiedPrime = 2 ∧ (S.ramifiedSign = 1 ∨ S.ramifiedSign = -1)) ∨
      (S.conductor = 2 ∧ S.ramifiedPrime = 2 ∧ S.ramifiedSign = -1)) ∧
    ∀ j ∈ Finset.Icc 1 3, (S.eval : ArithmeticFunction ℤ) (S.tripleStart + j) = 1
/-- Ground specification for `hudsonOddPrime 5 1` with triple `(4, 5, 6)` starting at `3`. -/
def hudsonFivePlusSpec : HudsonProfileSpec where
  conductor := 5
  ramifiedPrime := 5
  ramifiedSign := 1
  tripleStart := 3
/-- Ground specification for `hudsonOddPrime 7 (-1)` with triple `(21, 22, 23)` starting at `20`. -/
def hudsonSevenMinusSpec : HudsonProfileSpec where
  conductor := 7
  ramifiedPrime := 7
  ramifiedSign := -1
  tripleStart := 20
/-- Ground specification for `hudsonModFour 1` with triple `(8, 9, 10)` starting at `7`. -/
def hudsonFourPlusSpec : HudsonProfileSpec where
  conductor := 4
  ramifiedPrime := 2
  ramifiedSign := 1
  tripleStart := 7
/-- Evaluation of `hudsonFivePlusSpec` recovers `hudsonOddPrime 5 1`. -/
@[scoped simp]
theorem hudsonFivePlusSpec_eval {R : Type*} [CommRing R] :
    (hudsonFivePlusSpec.eval : ArithmeticFunction R) = hudsonOddPrime 5 1 := by
  simp [HudsonProfileSpec.eval, hudsonFivePlusSpec]
/-- Evaluation of `hudsonSevenMinusSpec` recovers `hudsonOddPrime 7 (-1)`. -/
@[scoped simp]
theorem hudsonSevenMinusSpec_eval {R : Type*} [CommRing R] :
    (hudsonSevenMinusSpec.eval : ArithmeticFunction R) = hudsonOddPrime 7 (-1) := by
  simp [HudsonProfileSpec.eval, hudsonSevenMinusSpec]
/-- Evaluation of `hudsonFourPlusSpec` recovers `hudsonModFour 1`. -/
@[scoped simp]
theorem hudsonFourPlusSpec_eval {R : Type*} [CommRing R] :
    (hudsonFourPlusSpec.eval : ArithmeticFunction R) = hudsonModFour 1 := by
  simp [HudsonProfileSpec.eval, hudsonFourPlusSpec]
/-- Closed validity theorem for `hudsonFivePlusSpec`. -/
theorem hudsonFivePlusSpec_isAdmissible : hudsonFivePlusSpec.IsAdmissible := by
  refine ⟨Or.inl ⟨by decide, rfl, Or.inl rfl⟩, ?_⟩
  rw [hudsonFivePlusSpec_eval]
  exact triple_hudsonOddPrime_five_one
/-- Closed validity theorem for `hudsonSevenMinusSpec`. -/
theorem hudsonSevenMinusSpec_isAdmissible : hudsonSevenMinusSpec.IsAdmissible := by
  refine ⟨Or.inl ⟨by decide, rfl, Or.inr rfl⟩, ?_⟩
  rw [hudsonSevenMinusSpec_eval]
  exact triple_hudsonOddPrime_seven_neg_one
/-- Closed validity theorem for `hudsonFourPlusSpec`. -/
theorem hudsonFourPlusSpec_isAdmissible : hudsonFourPlusSpec.IsAdmissible := by
  refine ⟨Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩), ?_⟩
  rw [hudsonFourPlusSpec_eval]
  exact triple_hudsonModFour_one
private lemma intCast_pm_one {R : Type*} [Ring R] {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (s : R) = 1 ∨ (s : R) = -1 := by
  rcases hs with rfl | rfl
  · exact Or.inl Int.cast_one
  · right
    rw [Int.cast_neg, Int.cast_one]
/-- Every valid `HudsonProfileSpec` realizes `HasMaxSignRunThree` over `[CommRing R] [NeZero 2]`. -/
theorem HudsonProfileSpec.hasMaxSignRunThree {R : Type*} [CommRing R] [NeZero (2 : R)]
    {S : HudsonProfileSpec} (hS : S.IsAdmissible) :
    HasMaxSignRunThree (S.eval : ArithmeticFunction R) := by
  rcases hS.1 with ⟨hq, _, hsign⟩ | ⟨hc, _, hsign⟩ | ⟨hc, _, _⟩
  · have hne2 : S.conductor ≠ 2 := ne_two_of_mem_hudsonOddPrimes hq
    have hne4 : S.conductor ≠ 4 := fun h4 ↦ absurd (h4 ▸ hq) (by decide)
    have hev :
        (S.eval : ArithmeticFunction R) = hudsonOddPrime S.conductor (S.ramifiedSign : R) := by
      simp [HudsonProfileSpec.eval, hne2, hne4]
    rw [hev]
    exact ⟨exists_triple_hudsonOddPrime hq (intCast_pm_one hsign),
      not_exists_quadruple_hudsonOddPrime hq _⟩
  · have hev : (S.eval : ArithmeticFunction R) = hudsonModFour (S.ramifiedSign : R) := by
      simp [HudsonProfileSpec.eval, hc]
    rw [hev]
    exact ⟨exists_triple_hudsonModFour (intCast_pm_one hsign),
      not_exists_quadruple_hudsonModFour _⟩
  · have hev : (S.eval : ArithmeticFunction R) = hudsonDyadic := by
      simp [HudsonProfileSpec.eval, hc]
    rw [hev]
    exact ⟨exists_triple_hudsonDyadic, not_exists_quadruple_hudsonDyadic⟩
end HildebrandAndSpec

end NumberTheory.ArithmeticFunction.HudsonCharacterProfiles
