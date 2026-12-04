module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ExponentialSum.LaurentPolyPrime
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Hua's Complete Polynomial Exponential Sum Bound

This module establishes Hua's upper bound for complete polynomial exponential sums modulo an
arbitrary positive integer $q$:
$$
  S(q; a) = \sum_{u = 0}^{q - 1} e\!\left(\frac{1}{q} \sum_{k = 1}^{K} a_k u^k\right),
$$
showing that for every degree $K \ge 2$ and every $\varepsilon > 0$ there exists an explicit
constant $C(K, \varepsilon) > 0$ such that for all $q \ge 1$ and $a \in \mathbb{Z}^K$,
$$
  |S(q; a)| \le C(K, \varepsilon)\, \gcd(q, a_1, \dots, a_K)^{1/K}\, q^{1 - 1/K + \varepsilon}.
$$

The proof holds under standard Lean axioms and proceeds in four stages:
1. **Tuple gcd and twisted CRT multiplicativity**: `Nat.tupleGcd`, basic properties of
   `CircleMethod.completePolyModSum` (equality with the shifted sum over $\{1, \dots, q\}$ and
   `ZMod.stdAddChar`), and twisted Chinese Remainder Theorem multiplicativity for coprime moduli.
2. **Prime moduli via Bombieri--Weil**: reduction to
   `ExponentialSum.norm_laurentExpSum_oneVar_prime_le` for primes $p > K$ and the trivial bound
   for $p \le K$.
3. **Prime-power induction (Hua's reduction)**: strong induction on the exponent $h \ge 1$ using
   $p$-adic content of the formal derivative, Taylor expansion modulo $p^h$, geometric-sum
   cancellation away from roots of the reduced primitive derivative, and root-multiplicity
   monotonicity for shifted polynomials $f(\mu_0 + p X) - f(\mu_0)$, followed by factoring out
   $\gcd(p^h, a_1, \dots, a_K)$.
4. **General moduli**: prime-power factorization of $q$ and the sub-polynomial bound
   $A^{\omega(q)} \le A^{\lfloor A^{1/\varepsilon} \rfloor + 1} q^\varepsilon$.

## Main declarations

- `Nat.tupleGcd`, `Nat.tupleGcd_def`, `Nat.dvd_tupleGcd_iff`, `Nat.tupleGcd_dvd_left`,
  `Nat.tupleGcd_dvd_coeff`, `Nat.tupleGcd_pos_of_pos`, `Nat.tupleGcd_one`,
  `Nat.tupleGcd_zero_coeff`, `Nat.tupleGcd_mul_pow_of_coprime`, `Nat.tupleGcd_mul_of_coprime`:
  greatest common divisor of a modulus $q$ and an integer coefficient tuple.
- `CircleMethod.completePolyModSum`, `CircleMethod.completePolyModSum_def`,
  `CircleMethod.completePolyModSum_zero_mod`, `CircleMethod.completePolyModSum_one`,
  `CircleMethod.completePolyModSum_eq_sum_Icc`, `CircleMethod.completePolyModSum_eq_sum_zmod`,
  `CircleMethod.norm_completePolyModSum_le`, `CircleMethod.completePolyModSum_mul_of_coprime`:
  complete polynomial exponential sum modulo $q$, summation-range invariance, `ZMod` character
  identification, trivial bound, and twisted CRT multiplicativity.
- `CircleMethod.norm_completePolyModSum_prime_le`: univariate Weil bound at prime moduli.
- `CircleMethod.huaPrimePowConst`, `CircleMethod.norm_completePolyModSum_prime_pow_le`,
  `CircleMethod.norm_completePolyModSum_prime_pow_le_gcd`: prime-power Hua bounds for primitive
  and arbitrary integer tuples.
- `CircleMethod.norm_completePolyModSum_le_primeFactors_pow`, `CircleMethod.huaBoundConst`,
  `CircleMethod.huaBoundConst_pos`, `CircleMethod.norm_completePolyModSum_le_huaBoundConst`,
  `CircleMethod.exists_hua_completePolyModSum_bound`: explicit and existential Hua bounds for all
  positive moduli $q$.
- `Nat.tupleGcd_four_quadratic_witness`, `Nat.tupleGcd_four_even_witness`,
  `CircleMethod.completePolyModSum_two_four_witness`: concrete evaluations verifying `Nat.tupleGcd`
  and `CircleMethod.completePolyModSum`.
-/

@[expose] public section

open Finset

/-! ### 1. Tuple greatest common divisor with a modulus -/

namespace Nat

/-- Greatest common divisor $\gcd(q, a_1, \dots, a_K)$ of a natural modulus `q` and an integer
coefficient tuple `a : Fin K → ℤ`. -/
def tupleGcd {K : ℕ} (q : ℕ) (a : Fin K → ℤ) : ℕ :=
  Nat.gcd q (Finset.univ.gcd fun k ↦ (a k).natAbs)

/-- Definitional expansion of `Nat.tupleGcd`. -/
theorem tupleGcd_def {K : ℕ} (q : ℕ) (a : Fin K → ℤ) :
    tupleGcd q a = Nat.gcd q (Finset.univ.gcd fun k ↦ (a k).natAbs) := rfl

/-- Divisibility characterization of `Nat.tupleGcd`: a natural number `d` divides `tupleGcd q a`
if and only if `d` divides `q` and `(d : ℤ)` divides every coefficient `a k`. -/
@[grind =]
theorem dvd_tupleGcd_iff {K : ℕ} {q d : ℕ} {a : Fin K → ℤ} :
    d ∣ tupleGcd q a ↔ d ∣ q ∧ ∀ k : Fin K, (d : ℤ) ∣ a k := by
  rw [tupleGcd_def, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
  simp [Int.natCast_dvd]

/-- `Nat.tupleGcd q a` divides the modulus `q`. -/
@[simp]
theorem tupleGcd_dvd_left {K : ℕ} (q : ℕ) (a : Fin K → ℤ) : tupleGcd q a ∣ q :=
  (dvd_tupleGcd_iff.mp dvd_rfl).1

/-- `(Nat.tupleGcd q a : ℤ)` divides every coefficient `a k`. -/
@[simp]
theorem tupleGcd_dvd_coeff {K : ℕ} (q : ℕ) (a : Fin K → ℤ) (k : Fin K) :
    (tupleGcd q a : ℤ) ∣ a k :=
  (dvd_tupleGcd_iff.mp dvd_rfl).2 k

/-- For every positive modulus `q > 0`, `Nat.tupleGcd q a` is strictly positive. -/
theorem tupleGcd_pos_of_pos {K : ℕ} {q : ℕ} (hq : 0 < q) (a : Fin K → ℤ) :
    0 < tupleGcd q a :=
  Nat.pos_of_dvd_of_pos (tupleGcd_dvd_left q a) hq

/-- At modulus `1`, `Nat.tupleGcd 1 a = 1`. -/
@[simp, grind =]
theorem tupleGcd_one {K : ℕ} (a : Fin K → ℤ) : tupleGcd 1 a = 1 :=
  Nat.dvd_one.mp (tupleGcd_dvd_left 1 a)

/-- For the zero coefficient tuple, `Nat.tupleGcd q 0 = q`. -/
@[simp, grind =]
theorem tupleGcd_zero_coeff {K : ℕ} (q : ℕ) : tupleGcd q (0 : Fin K → ℤ) = q :=
  Nat.dvd_antisymm (tupleGcd_dvd_left q 0) (dvd_tupleGcd_iff.mpr ⟨dvd_rfl, fun _ ↦ dvd_zero _⟩)

/-- Twisting coefficients by powers of a coprime integer `q₂` preserves `Nat.tupleGcd q₁`. -/
theorem tupleGcd_mul_pow_of_coprime {K : ℕ} {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (a : Fin K → ℤ) :
    tupleGcd q₁ (fun k ↦ a k * (q₂ : ℤ) ^ k.val) = tupleGcd q₁ a := by
  refine Nat.dvd_antisymm (dvd_tupleGcd_iff.mpr ⟨tupleGcd_dvd_left q₁ _, fun k ↦ ?_⟩)
    (dvd_tupleGcd_iff.mpr ⟨tupleGcd_dvd_left q₁ a, fun k ↦
      dvd_mul_of_dvd_left (tupleGcd_dvd_coeff q₁ a k) _⟩)
  set d := tupleGcd q₁ (fun k ↦ a k * (q₂ : ℤ) ^ k.val)
  have hdk := Int.natCast_dvd.mp (tupleGcd_dvd_coeff q₁ (fun k ↦ a k * (q₂ : ℤ) ^ k.val) k)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hdk
  exact Int.natCast_dvd.mpr
    (((hcop.coprime_dvd_left (tupleGcd_dvd_left q₁ _)).pow_right k.val).dvd_of_dvd_mul_right hdk)

/-- Multiplicativity of `Nat.tupleGcd` in coprime moduli. -/
theorem tupleGcd_mul_of_coprime {K : ℕ} {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (a : Fin K → ℤ) :
    tupleGcd (q₁ * q₂) a = tupleGcd q₁ a * tupleGcd q₂ a := by
  have hcop_g : Nat.Coprime (tupleGcd q₁ a) (tupleGcd q₂ a) :=
    (hcop.coprime_dvd_left (tupleGcd_dvd_left q₁ a)).coprime_dvd_right (tupleGcd_dvd_left q₂ a)
  refine Nat.dvd_antisymm ?_ (dvd_tupleGcd_iff.mpr
    ⟨Nat.mul_dvd_mul (tupleGcd_dvd_left q₁ a) (tupleGcd_dvd_left q₂ a), fun k ↦
      Int.natCast_dvd.mpr (hcop_g.mul_dvd_of_dvd_of_dvd
        (Int.natCast_dvd.mp (tupleGcd_dvd_coeff q₁ a k))
        (Int.natCast_dvd.mp (tupleGcd_dvd_coeff q₂ a k)))⟩)
  set g := tupleGcd (q₁ * q₂) a
  have hmul : g = Nat.gcd g q₁ * Nat.gcd g q₂ := by
    have h := Nat.Coprime.gcd_mul g hcop
    rwa [Nat.gcd_eq_left (tupleGcd_dvd_left (q₁ * q₂) a)] at h
  rw [hmul]
  refine Nat.mul_dvd_mul
    (dvd_tupleGcd_iff.mpr ⟨Nat.gcd_dvd_right g q₁, fun k ↦
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left g q₁)).trans (tupleGcd_dvd_coeff _ a k)⟩)
    (dvd_tupleGcd_iff.mpr ⟨Nat.gcd_dvd_right g q₂, fun k ↦
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left g q₂)).trans (tupleGcd_dvd_coeff _ a k)⟩)

end Nat

/-! ### 2. Complete polynomial exponential sums modulo `q` and twisted CRT multiplicativity -/

namespace CircleMethod

/-- Complete polynomial exponential sum modulo `q`:
$S(q; a) = \sum_{u = 0}^{q - 1} e\!\left(\frac{1}{q} \sum_{k = 1}^{K} a_k u^k\right)$. -/
noncomputable def completePolyModSum (K q : ℕ) (a : Fin K → ℤ) : ℂ :=
  ∑ u ∈ Finset.range q,
    stdExp ((∑ k : Fin K, (a k : ℝ) * (u : ℝ) ^ (k.val + 1)) / (q : ℝ))

/-- Definitional expansion of `CircleMethod.completePolyModSum`. -/
theorem completePolyModSum_def (K q : ℕ) (a : Fin K → ℤ) :
    completePolyModSum K q a =
      ∑ u ∈ Finset.range q,
        stdExp ((∑ k : Fin K, (a k : ℝ) * (u : ℝ) ^ (k.val + 1)) / (q : ℝ)) := rfl

/-- At modulus `0`, `CircleMethod.completePolyModSum` vanishes. -/
@[simp, grind =]
theorem completePolyModSum_zero_mod (K : ℕ) (a : Fin K → ℤ) :
    completePolyModSum K 0 a = 0 := by simp [completePolyModSum_def]

/-- At modulus `1`, `CircleMethod.completePolyModSum` equals `1`. -/
@[simp, grind =]
theorem completePolyModSum_one (K : ℕ) (a : Fin K → ℤ) :
    completePolyModSum K 1 a = 1 := by simp [completePolyModSum_def]

/-- Shifting the summation range from `[0, q)` to `[1, q]` leaves `completePolyModSum` unchanged
by periodicity modulo `q`. -/
theorem completePolyModSum_eq_sum_Icc (K q : ℕ) (a : Fin K → ℤ) :
    completePolyModSum K q a =
      ∑ u ∈ Finset.Icc 1 q,
        stdExp ((∑ k : Fin K, (a k : ℝ) * (u : ℝ) ^ (k.val + 1)) / (q : ℝ)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [completePolyModSum_def]
  have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [completePolyModSum_def, hrange, hIcc, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp)]
  congr 1
  have hq_val : (∑ k : Fin K, (a k : ℝ) * (q : ℝ) ^ (k.val + 1)) / (q : ℝ) =
      ((∑ k : Fin K, a k * (q : ℤ) ^ k.val : ℤ) : ℝ) := by
    push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hq)]
  rw [hq_val, stdExp_intCast]; simp

/-- Identification of `CircleMethod.completePolyModSum` with a sum of `ZMod.stdAddChar` over
`ZMod q`. -/
theorem completePolyModSum_eq_sum_zmod (K q : ℕ) [NeZero q] (a : Fin K → ℤ) :
    completePolyModSum K q a =
      ∑ u : ZMod q,
        (ZMod.stdAddChar (∑ k : Fin K, (a k : ZMod q) * u ^ (k.val + 1)) : ℂ) := by
  rw [completePolyModSum_def]
  refine Finset.sum_bij (fun u _ ↦ (u : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₂)] at hv
  · exact fun u _ ↦ ⟨u.val, Finset.mem_range.mpr u.val_lt, ZMod.natCast_zmod_val u⟩
  · intro u _
    have hm : (∑ k : Fin K, (a k : ℝ) * (u : ℝ) ^ (k.val + 1)) / (q : ℝ) =
        ((∑ k : Fin K, a k * (u : ℤ) ^ (k.val + 1) : ℤ) : ℝ) / (q : ℝ) := by push_cast; rfl
    rw [hm, stdExp_div_eq_stdAddChar]; congr 2; push_cast; rfl

/-- Trivial triangle-inequality upper bound `‖completePolyModSum K q a‖ ≤ q`. -/
theorem norm_completePolyModSum_le (K q : ℕ) (a : Fin K → ℤ) :
    ‖completePolyModSum K q a‖ ≤ (q : ℝ) := by
  rw [completePolyModSum_def]
  exact (norm_sum_le _ _).trans (by simp)

private lemma stdExp_div_eq_of_dvd_sub {q : ℕ} (hq : q ≠ 0) {m₁ m₂ : ℤ}
    (hdvd : (q : ℤ) ∣ m₁ - m₂) :
    stdExp ((m₁ : ℝ) / (q : ℝ)) = stdExp ((m₂ : ℝ) / (q : ℝ)) := by
  rcases hdvd with ⟨r, hr⟩
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hr' : (m₁ : ℝ) - (m₂ : ℝ) = (q : ℝ) * (r : ℝ) := by exact_mod_cast hr
  rw [show (m₁ : ℝ) / (q : ℝ) = (m₂ : ℝ) / (q : ℝ) + (r : ℤ) by field_simp [hq']; linarith,
    stdExp_add_intCast]

private lemma mul_dvd_add_pow_sub_pow_add_pow (A B : ℤ) (n : ℕ) :
    A * B ∣ (A + B) ^ (n + 1) - (A ^ (n + 1) + B ^ (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (A + B) ^ (n + 2) - (A ^ (n + 2) + B ^ (n + 2)) =
        (A + B) * ((A + B) ^ (n + 1) - (A ^ (n + 1) + B ^ (n + 1))) +
          A * B * (A ^ n + B ^ n) by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

private lemma zmod_twisted_term_eq {K q₁ q₂ : ℕ} [NeZero q₁] (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (a : Fin K → ℤ) (u₁ : ZMod q₁) :
    (ZMod.stdAddChar (∑ k : Fin K,
        ((a k * (q₂ : ℤ) ^ k.val : ℤ) : ZMod q₁) * u₁ ^ (k.val + 1)) : ℂ) =
      stdExp (((∑ k : Fin K, a k * ((q₂ : ℤ) * (u₁.val : ℤ)) ^ (k.val + 1) : ℤ) : ℝ) /
        ((q₁ * q₂ : ℕ) : ℝ)) := by
  set n₁ := ∑ k : Fin K, (a k * (q₂ : ℤ) ^ k.val) * (u₁.val : ℤ) ^ (k.val + 1)
  have heq : ((∑ k : Fin K, a k * ((q₂ : ℤ) * (u₁.val : ℤ)) ^ (k.val + 1) : ℤ) : ℝ) /
      ((q₁ * q₂ : ℕ) : ℝ) = (n₁ : ℝ) / (q₁ : ℝ) := by
    simp only [n₁]; push_cast; rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, pow_succ]
    field_simp [Nat.cast_ne_zero.mpr hq₁, Nat.cast_ne_zero.mpr hq₂]
  rw [heq, stdExp_div_eq_stdAddChar]; congr 2
  simp [n₁]

/-- Twisted Chinese Remainder Theorem multiplicativity for `CircleMethod.completePolyModSum`:
for coprime moduli `q₁, q₂`,
$S(q_1 q_2; a) = S(q_1; (a_k q_2^{k-1}))\, S(q_2; (a_k q_1^{k-1}))$. -/
theorem completePolyModSum_mul_of_coprime (K : ℕ) {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (a : Fin K → ℤ) :
    completePolyModSum K (q₁ * q₂) a =
      completePolyModSum K q₁ (fun k ↦ a k * (q₂ : ℤ) ^ k.val) *
        completePolyModSum K q₂ (fun k ↦ a k * (q₁ : ℤ) ^ k.val) := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁; · simp
  rcases eq_or_ne q₂ 0 with rfl | hq₂; · simp
  have : NeZero q₁ := ⟨hq₁⟩
  have : NeZero q₂ := ⟨hq₂⟩
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero hq₁ hq₂⟩
  let φ : ZMod q₁ × ZMod q₂ → ZMod (q₁ * q₂) := fun p ↦
    ((q₂ * p.1.val + q₁ * p.2.val : ℕ) : ZMod (q₁ * q₂))
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ heq ↦ ?_,
      by simp [ZMod.card]⟩
    have h1 := congrArg (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) heq
    have h2 := congrArg (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) heq
    dsimp only [φ] at h1 h2
    rw [map_natCast, map_natCast] at h1 h2
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, zero_add,
      ZMod.natCast_zmod_val] at h1 h2
    exact Prod.ext (((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm).mul_left_cancel h1)
      (((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop).mul_left_cancel h2)
  rw [completePolyModSum_eq_sum_zmod, completePolyModSum_eq_sum_zmod,
    completePolyModSum_eq_sum_zmod, Fintype.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_bijective φ hφ_bij _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun ⟨u₁, u₂⟩ _ ↦ ?_
  set m := ∑ k : Fin K, a k * ((q₂ : ℤ) * (u₁.val : ℤ) + (q₁ : ℤ) * (u₂.val : ℤ)) ^ (k.val + 1)
  set m₁ := ∑ k : Fin K, a k * ((q₂ : ℤ) * (u₁.val : ℤ)) ^ (k.val + 1)
  set m₂ := ∑ k : Fin K, a k * ((q₁ : ℤ) * (u₂.val : ℤ)) ^ (k.val + 1)
  have hLHS : (ZMod.stdAddChar (∑ k : Fin K, (a k : ZMod (q₁ * q₂)) * (φ (u₁, u₂)) ^ (k.val + 1)) :
      ℂ) = stdExp ((m : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by
    rw [stdExp_div_eq_stdAddChar]; congr 2; simp [m, φ]
  have hdvd : ((q₁ * q₂ : ℕ) : ℤ) ∣ m - (m₁ + m₂) := by
    have hsub : m - (m₁ + m₂) = ∑ k : Fin K, a k *
        (((q₂ : ℤ) * (u₁.val : ℤ) + (q₁ : ℤ) * (u₂.val : ℤ)) ^ (k.val + 1) -
          (((q₂ : ℤ) * (u₁.val : ℤ)) ^ (k.val + 1) +
            ((q₁ : ℤ) * (u₂.val : ℤ)) ^ (k.val + 1))) := by
      simp only [m, m₁, m₂, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub]
    refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right ?_ (a k)
    exact dvd_trans ⟨(u₁.val : ℤ) * (u₂.val : ℤ), by push_cast; ring⟩
      (mul_dvd_add_pow_sub_pow_add_pow _ _ k.val)
  rw [hLHS, zmod_twisted_term_eq hq₁ hq₂ a u₁, zmod_twisted_term_eq hq₂ hq₁ a u₂,
    show ((q₂ * q₁ : ℕ) : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) by rw [mul_comm],
    ← stdExp_add, ← add_div, ← Int.cast_add]
  exact stdExp_div_eq_of_dvd_sub (mul_ne_zero hq₁ hq₂) hdvd

/-! ### 3. Univariate Weil bound at prime moduli -/

/-- Univariate Weil bound for complete polynomial exponential sums at a prime modulus `p`:
for `K ≥ 2`, `p` prime, and `a : Fin K → ℤ` not all divisible by `p`,
$\|S(p; a)\| \le (K + 1) p^{1 - 1/K}$. -/
theorem norm_completePolyModSum_prime_le {K p : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (a : Fin K → ℤ) (hprim : ¬ ∀ k : Fin K, (p : ℤ) ∣ a k) :
    ‖completePolyModSum K p a‖ ≤ ((K : ℝ) + 1) * (p : ℝ) ^ (1 - 1 / (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  by_cases hpK : p ≤ K
  · have hpow : (p : ℝ) ^ (1 / (K : ℝ)) ≤ (K : ℝ) + 1 := by
      calc (p : ℝ) ^ (1 / (K : ℝ)) ≤ (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1
              (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) hK_pos.le)
        _ = (p : ℝ) := Real.rpow_one _
        _ ≤ (K : ℝ) + 1 := by exact_mod_cast hpK.trans (Nat.le_succ K)
    calc ‖completePolyModSum K p a‖ ≤ (p : ℝ) := norm_completePolyModSum_le K p a
      _ = (p : ℝ) ^ (1 / (K : ℝ)) * (p : ℝ) ^ (1 - 1 / (K : ℝ)) := by
          rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]
      _ ≤ ((K : ℝ) + 1) * (p : ℝ) ^ (1 - 1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  · push Not at hpK
    have : Fact p.Prime := ⟨hp⟩
    classical
    let S : Finset (Fin K) := Finset.univ.filter fun k ↦ (a k : ZMod p) ≠ 0
    have hS_ne : S.Nonempty := by
      push Not at hprim; obtain ⟨k, hk⟩ := hprim
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]⟩⟩
    obtain ⟨k₀, hk₀S, hk₀max⟩ := Finset.exists_max_image S (fun k : Fin K ↦ k.val + 1) hS_ne
    let d : ℕ := k₀.val + 1
    have hd_le : d ≤ K := k₀.isLt
    let g : AddMonoidAlgebra (ZMod p) ℤ :=
      ∑ k : Fin K, AddMonoidAlgebra.single ((k.val + 1 : ℕ) : ℤ) (a k : ZMod p)
    have hg_coeff : ∀ e : ℤ, g.coeff e =
        ∑ k : Fin K, if ((k.val + 1 : ℕ) : ℤ) = e then (a k : ZMod p) else 0 := fun e ↦ by
      rw [show g = ∑ k : Fin K, AddMonoidAlgebra.single ((k.val + 1 : ℕ) : ℤ) (a k : ZMod p)
        from rfl, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hg_supp_mem : ∀ e ∈ g.coeff.support, ∃ k ∈ S, e = ((k.val + 1 : ℕ) : ℤ) := by
      intro e he; rw [Finsupp.mem_support_iff, hg_coeff] at he
      by_contra hnone; push Not at hnone
      refine he (Finset.sum_eq_zero fun k _ ↦ ?_)
      split_ifs with h
      · by_contra hne
        exact hnone k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩) h.symm
      · rfl
    have hbw := ExponentialSum.norm_laurentExpSum_oneVar_prime_le g 0 d (Or.inr (by omega))
      (fun e he ↦ by obtain ⟨k, -, rfl⟩ := hg_supp_mem e he; omega)
      (fun e he ↦ by obtain ⟨k, hkS, rfl⟩ := hg_supp_mem e he; exact_mod_cast hk₀max k hkS)
      (fun h ↦ by omega)
      (fun _ ↦ by
        rw [Finsupp.mem_support_iff, hg_coeff, Finset.sum_eq_single k₀]
        · simpa [d] using (Finset.mem_filter.mp hk₀S).2
        · intro k' _ hne
          have hne' : ((k'.val + 1 : ℕ) : ℤ) ≠ (d : ℤ) := fun h ↦ hne (Fin.ext (by omega))
          exact ite_eq_right_iff.mpr fun h ↦ (hne' h).elim
        · intro h; exact (h (Finset.mem_univ k₀)).elim)
      (fun h ↦ by omega)
      (fun _ ↦ Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hd_le hpK))
    rw [zero_add] at hbw
    have heval : ∀ u : (ZMod p)ˣ,
        (g.coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) =
          ∑ k : Fin K, (a k : ZMod p) * (u : ZMod p) ^ (k.val + 1) := fun u ↦ by
      have hsum : ∀ (s : Finset (Fin K)) (F : Fin K → AddMonoidAlgebra (ZMod p) ℤ),
          ((∑ k ∈ s, F k).coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) =
            ∑ k ∈ s, ((F k).coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) := by
        intro s F; induction s using Finset.induction_on with
        | empty => simp
        | insert k t hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, AddMonoidAlgebra.coeff_add,
            Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have hsplit : completePolyModSum K p a = 1 + ∑ u : (ZMod p)ˣ,
        (ZMod.stdAddChar (g.coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) : ℂ) := by
      rw [completePolyModSum_eq_sum_zmod,
        show (Finset.univ : Finset (ZMod p)) = insert 0 (Finset.univ.erase 0) by
          ext x; simp,
        Finset.sum_insert (Finset.notMem_erase 0 _)]
      congr 1
      · simp
      · refine Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.ne_of_mem_erase hx))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
          (fun u _ ↦ ⟨(u : ZMod p), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩,
            Units.ext rfl⟩)
          (fun x _ ↦ by rw [heval]; rfl)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp1
    have hsqrt_le : Real.sqrt p ≤ (p : ℝ) ^ (1 - 1 / (K : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      have : (1 : ℝ) / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
      linarith
    calc ‖completePolyModSum K p a‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ u : (ZMod p)ˣ,
            (ZMod.stdAddChar (g.coeff.sum fun e c ↦ c * ((u ^ e : (ZMod p)ˣ) : ZMod p)) : ℂ)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 1 + (d : ℝ) * Real.sqrt p := by rw [norm_one]; exact add_le_add le_rfl hbw
      _ ≤ ((K : ℝ) + 1) * Real.sqrt p := by
          have : (d : ℝ) ≤ K := by exact_mod_cast hd_le
          nlinarith [Real.sqrt_nonneg p]
      _ ≤ ((K : ℝ) + 1) * (p : ℝ) ^ (1 - 1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

/-! ### 4. Polynomial `p`-adic content and Hua's prime-power induction -/

section PrimePowerInduction

open Polynomial

private noncomputable def polyOfCoeff {K : ℕ} (a : Fin K → ℤ) : ℤ[X] :=
  ∑ k : Fin K, C (a k) * X ^ (k.val + 1)

private def coeffOfPoly (K : ℕ) (f : ℤ[X]) : Fin K → ℤ := fun k ↦ f.coeff (k.val + 1)

private noncomputable def polySum (q : ℕ) (f : ℤ[X]) : ℂ :=
  ∑ u ∈ Finset.range q, stdExp (((f.eval (u : ℤ) : ℤ) : ℝ) / (q : ℝ))

private lemma coeff_polyOfCoeff_zero {K : ℕ} (a : Fin K → ℤ) : (polyOfCoeff a).coeff 0 = 0 := by
  simp [polyOfCoeff]

private lemma coeff_polyOfCoeff_succ {K : ℕ} (a : Fin K → ℤ) (k : Fin K) :
    (polyOfCoeff a).coeff (k.val + 1) = a k := by
  rw [polyOfCoeff, finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro k' _ hne; rw [coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext (by omega))).elim
  · intro h; exact (h (Finset.mem_univ k)).elim

private lemma natDegree_polyOfCoeff_le {K : ℕ} (a : Fin K → ℤ) : (polyOfCoeff a).natDegree ≤ K := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [polyOfCoeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [coeff_C_mul_X_pow]; simp [show n ≠ k.val + 1 by omega]

private lemma eval_polyOfCoeff {K : ℕ} (a : Fin K → ℤ) (x : ℤ) :
    (polyOfCoeff a).eval x = ∑ k : Fin K, a k * x ^ (k.val + 1) := by
  simp [polyOfCoeff, eval_finsetSum]

private lemma completePolyModSum_eq_polySum {K q : ℕ} (a : Fin K → ℤ) :
    completePolyModSum K q a = polySum q (polyOfCoeff a) := by
  rw [completePolyModSum_def, polySum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eval_polyOfCoeff]; push_cast; rfl

private lemma polyOfCoeff_coeffOfPoly {K : ℕ} {f : ℤ[X]}
    (hf0 : f.coeff 0 = 0) (hfdeg : f.natDegree ≤ K) : polyOfCoeff (coeffOfPoly K f) = f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [coeff_polyOfCoeff_zero, hf0]
  · by_cases hnK : n ≤ K
    · let k : Fin K := ⟨n - 1, by omega⟩
      have hk : k.val + 1 = n := by dsimp [k]; omega
      rw [← hk, coeff_polyOfCoeff_succ, coeffOfPoly]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_polyOfCoeff_le _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hfdeg (by omega))]

private lemma norm_polySum_le (q : ℕ) (f : ℤ[X]) : ‖polySum q f‖ ≤ (q : ℝ) :=
  (norm_sum_le _ _).trans (by simp)

private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (a b : ℕ) (F : ℕ → α) :
    ∑ u ∈ Finset.range (a * b), F u =
      ∑ y ∈ Finset.range a, ∑ z ∈ Finset.range b, F (y + a * z) := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 + a * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨y, z⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hy, hz⟩
    rw [Finset.mem_range] at hy hz ⊢
    calc y + a * z < a + a * z := by omega
      _ = a * (z + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left a (by omega)
  · intro ⟨y₁, z₁⟩ hp₁ ⟨y₂, z₂⟩ hp₂ heq
    have hy₁ := Finset.mem_range.mp (Finset.mem_product.mp hp₁).1
    have hy₂ := Finset.mem_range.mp (Finset.mem_product.mp hp₂).1
    have hmod := congrArg (· % a) heq
    have hdiv := congrArg (· / a) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at hmod
    rw [Nat.add_mul_div_left _ _ ha_pos, Nat.add_mul_div_left _ _ ha_pos,
      Nat.div_eq_of_lt hy₁, Nat.div_eq_of_lt hy₂, zero_add, zero_add] at hdiv
    exact Prod.ext hmod hdiv
  · intro u hu
    rw [Finset.mem_range] at hu
    exact ⟨(u % a, u / a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u ha_pos),
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (mul_comm a b ▸ hu))⟩, Nat.mod_add_div u a⟩

private noncomputable def polyContentVal (p : ℕ) (f : ℤ[X]) : ℕ :=
  multiplicity p (f.support.gcd fun j ↦ (f.coeff j).natAbs)

private noncomputable def divIntPoly (f : ℤ[X]) (d : ℤ) : ℤ[X] :=
  ∑ j ∈ f.support, C (f.coeff j / d) * X ^ j

private lemma coeff_divIntPoly (f : ℤ[X]) (d : ℤ) (j : ℕ) :
    (divIntPoly f d).coeff j = f.coeff j / d := by
  classical
  rw [divIntPoly, finsetSum_coeff]
  by_cases hj : j ∈ f.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; rw [coeff_C_mul_X_pow]; simp [Ne.symm hne]
    · intro h; exact (h hj).elim
  · rw [Finset.sum_eq_zero]
    · simp [notMem_support_iff.mp hj]
    · intro i hi; rw [coeff_C_mul_X_pow]; simp [show j ≠ i from fun h ↦ hj (h ▸ hi)]

private lemma C_mul_divIntPoly {f : ℤ[X]} {d : ℤ} (hd : ∀ j, d ∣ f.coeff j) :
    C d * divIntPoly f d = f := by
  ext j; rw [coeff_C_mul, coeff_divIntPoly, Int.mul_ediv_cancel' (hd j)]

private lemma natDegree_divIntPoly_le (f : ℤ[X]) (d : ℤ) :
    (divIntPoly f d).natDegree ≤ f.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_divIntPoly, coeff_eq_zero_of_natDegree_lt hn, Int.zero_ediv]

private lemma gcd_support_ne_zero {f : ℤ[X]} (hf : f ≠ 0) :
    (f.support.gcd fun j ↦ (f.coeff j).natAbs) ≠ 0 := by
  obtain ⟨j, hj⟩ := support_nonempty.mpr hf
  intro h0
  have hd : (f.support.gcd fun j ↦ (f.coeff j).natAbs) ∣ (f.coeff j).natAbs := Finset.gcd_dvd hj
  rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
  exact (mem_support_iff.mp hj) hd

private lemma polyContentVal_dvd (p : ℕ) (f : ℤ[X]) (j : ℕ) :
    ((p ^ polyContentVal p f : ℕ) : ℤ) ∣ f.coeff j := by
  by_cases hj : j ∈ f.support
  · exact Int.natCast_dvd.mpr ((pow_multiplicity_dvd p _).trans (Finset.gcd_dvd hj))
  · rw [notMem_support_iff.mp hj]; exact dvd_zero _

private lemma polyContentVal_not_dvd_succ {p : ℕ} (hp : p.Prime) {f : ℤ[X]} (hf : f ≠ 0) :
    ∃ j : ℕ, ¬ ((p ^ (polyContentVal p f + 1) : ℕ) : ℤ) ∣ f.coeff j := by
  by_contra hall; push Not at hall
  have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (gcd_support_ne_zero hf)).mp
    (Finset.dvd_gcd fun j _ ↦ Int.natCast_dvd.mp (hall j))
  exact Nat.not_succ_le_self (polyContentVal p f) hle

private lemma le_polyContentVal {p : ℕ} (hp : p.Prime) {f : ℤ[X]} (hf : f ≠ 0) {n : ℕ}
    (hd : ∀ j, ((p ^ n : ℕ) : ℤ) ∣ f.coeff j) : n ≤ polyContentVal p f :=
  (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (gcd_support_ne_zero hf)).mp
    (Finset.dvd_gcd fun j _ ↦ Int.natCast_dvd.mp (hd j))

private lemma exists_not_dvd_divIntPoly_content {p : ℕ} (hp : p.Prime) {f : ℤ[X]} (hf : f ≠ 0) :
    ∃ j : ℕ, ¬ (p : ℤ) ∣ (divIntPoly f ((p ^ polyContentVal p f : ℕ) : ℤ)).coeff j := by
  obtain ⟨j, hj⟩ := polyContentVal_not_dvd_succ hp hf
  refine ⟨j, fun hd ↦ hj ?_⟩
  have hmul : f.coeff j = ((p ^ polyContentVal p f : ℕ) : ℤ) *
      (divIntPoly f ((p ^ polyContentVal p f : ℕ) : ℤ)).coeff j := by
    rw [coeff_divIntPoly, Int.mul_ediv_cancel' (polyContentVal_dvd p f j)]
  rw [hmul, pow_succ, Nat.cast_mul]; exact mul_dvd_mul_left _ hd

private lemma map_intCast_ne_zero_of_prim {p : ℕ} {g : ℤ[X]}
    (hg : ∃ j, ¬ (p : ℤ) ∣ g.coeff j) : g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  obtain ⟨j, hj⟩ := hg; intro h0
  have := congrArg (fun P : (ZMod p)[X] ↦ P.coeff j) h0
  rw [coeff_map, coeff_zero] at this
  exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this)

private noncomputable def primDeriv (p : ℕ) (f : ℤ[X]) : ℤ[X] :=
  divIntPoly f.derivative ((p ^ polyContentVal p f.derivative : ℕ) : ℤ)

private noncomputable def rootCount (p : ℕ) [Fact p.Prime] (f : ℤ[X]) : ℕ :=
  ((primDeriv p f).map (Int.castRingHom (ZMod p))).roots.card

private lemma eq_of_C_pow_mul_eq_of_prim {p : ℕ} (hp : p.Prime) {a b : ℕ} {g₁ g₂ : ℤ[X]}
    (hg₁ : ∃ j, ¬ (p : ℤ) ∣ g₁.coeff j) (hg₂ : ∃ j, ¬ (p : ℤ) ∣ g₂.coeff j)
    (heq : C ((p ^ a : ℕ) : ℤ) * g₁ = C ((p ^ b : ℕ) : ℤ) * g₂) : a = b ∧ g₁ = g₂ := by
  have hle : ∀ (a' b' : ℕ) (u v : ℤ[X]), (∃ j, ¬ (p : ℤ) ∣ u.coeff j) →
      C ((p ^ a' : ℕ) : ℤ) * u = C ((p ^ b' : ℕ) : ℤ) * v → b' ≤ a' := by
    intro a' b' u v hu h
    by_contra hlt; push Not at hlt; obtain ⟨j, hj⟩ := hu
    have hcj := congrArg (fun P : ℤ[X] ↦ P.coeff j) h
    simp only [coeff_C_mul] at hcj
    rw [show ((p ^ b' : ℕ) : ℤ) = ((p ^ a' : ℕ) : ℤ) * ((p ^ (b' - a') : ℕ) : ℤ) by
      rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hlt.le], mul_assoc] at hcj
    have hcan := mul_left_cancel₀ (by exact_mod_cast pow_ne_zero a' hp.ne_zero) hcj
    exact hj (hcan ▸ dvd_mul_of_dvd_left
      (by exact_mod_cast dvd_pow_self p (by omega : b' - a' ≠ 0)) _)
  have hab : a = b := le_antisymm (hle b a g₂ g₁ hg₂ heq.symm) (hle a b g₁ g₂ hg₁ heq)
  subst hab
  exact ⟨rfl, mul_left_cancel₀ (by rw [Ne, C_eq_zero]; exact_mod_cast pow_ne_zero a hp.ne_zero) heq⟩

private lemma poly_eval_add_sub_dvd_sq (f : ℤ[X]) (y w : ℤ) :
    w ^ 2 ∣ f.eval (y + w) - (f.eval y + f.derivative.eval y * w) := by
  induction f using Polynomial.induction_on with
  | C c => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [show (f₁ + f₂).eval (y + w) - ((f₁ + f₂).eval y + (f₁ + f₂).derivative.eval y * w) =
      (f₁.eval (y + w) - (f₁.eval y + f₁.derivative.eval y * w)) +
        (f₂.eval (y + w) - (f₂.eval y + f₂.derivative.eval y * w)) by
      simp only [eval_add, derivative_add]; ring]
    exact dvd_add ih₁ ih₂
  | monomial n c ih =>
    set p := C c * X ^ n
    rw [show C c * X ^ (n + 1) = p * X by simp [p, pow_succ, mul_assoc]]
    have hid : (p * X).eval (y + w) - ((p * X).eval y + (p * X).derivative.eval y * w) =
        (p.eval (y + w) - (p.eval y + p.derivative.eval y * w)) * (y + w) +
          p.derivative.eval y * w ^ 2 := by
      simp only [eval_mul, eval_X, derivative_mul, derivative_X, mul_one, eval_add]; ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)

private lemma poly_eval_add_sub_dvd (f : ℤ[X]) (y w : ℤ) : w ∣ f.eval (y + w) - f.eval y := by
  rw [show f.eval (y + w) - f.eval y =
    (f.eval (y + w) - (f.eval y + f.derivative.eval y * w)) + f.derivative.eval y * w by ring]
  exact dvd_add ((dvd_pow_self w two_ne_zero).trans (poly_eval_add_sub_dvd_sq f y w))
    (dvd_mul_left w _)

private lemma dvd_eval_add_mul_iff (g : ℤ[X]) {d a : ℤ} (hda : d ∣ a) (y z : ℤ) :
    d ∣ g.eval (y + a * z) ↔ d ∣ g.eval y := by
  have hd : d ∣ g.eval (y + a * z) - g.eval y :=
    (dvd_mul_of_dvd_left hda z).trans (poly_eval_add_sub_dvd g y (a * z))
  exact ⟨fun h ↦ by have := dvd_sub h hd; rwa [sub_sub_cancel] at this,
    fun h ↦ by have := dvd_add h hd; rwa [add_sub_cancel] at this⟩

private lemma sum_range_mul_stdExp_poly {q m : ℕ} (hq : q ≠ 0) (f : ℤ[X]) :
    ∑ u ∈ Finset.range (q * m), stdExp (((f.eval (u : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
      (m : ℂ) * polySum q f := by
  rw [sum_range_mul_eq, polySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hterm : ∀ r ∈ Finset.range m,
      stdExp (((f.eval ((w + q * r : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
        stdExp (((f.eval (w : ℤ) : ℤ) : ℝ) / (q : ℝ)) := fun r _ ↦ by
    refine stdExp_div_eq_of_dvd_sub hq ?_
    push_cast; exact (dvd_mul_right (q : ℤ) (r : ℤ)).trans (poly_eval_add_sub_dvd f w _)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma coeff_comp_C_mul_X (P : ℤ[X]) (c : ℤ) (j : ℕ) :
    (P.comp (C c * X)).coeff j = P.coeff j * c ^ j := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [add_comp, coeff_add, ihp, ihq, coeff_add, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma stdExp_eq_one_iff (α : ℝ) : stdExp α = 1 ↔ ∃ m : ℤ, α = m := by
  rw [stdExp_def, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm]; push_cast; ring⟩⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_left_cancel₀ h2piI (show (2 * (Real.pi : ℂ) * Complex.I) * (α : ℂ) =
    (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) by rw [hm]; ring)

private lemma sum_range_stdExp_div_eq_zero {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) :
    ∑ z ∈ Finset.range (p ^ e), stdExp ((c : ℝ) * (z : ℝ) / (p : ℝ)) = 0 := by
  set ζ : ℂ := stdExp ((c : ℝ) / (p : ℝ))
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨m, hm⟩ := (stdExp_eq_one_iff _).mp h1
    rw [div_eq_iff hp'] at hm
    exact hc ⟨m, by exact_mod_cast (by linarith : (c : ℝ) = (p : ℝ) * (m : ℝ))⟩
  have hterm : ∀ z : ℕ, stdExp ((c : ℝ) * (z : ℝ) / (p : ℝ)) = ζ ^ z := fun z ↦ by
    rw [show (c : ℝ) * (z : ℝ) / (p : ℝ) = (z : ℝ) * ((c : ℝ) / (p : ℝ)) by ring, stdExp_nat_mul]
  simp_rw [hterm, geom_sum_eq hζ_ne]
  have hpow : ζ ^ (p ^ e) = 1 := by
    rw [← stdExp_nat_mul, show ((p ^ e : ℕ) : ℝ) * ((c : ℝ) / (p : ℝ)) =
      (((p ^ (e - 1) : ℕ) : ℤ) * c : ℤ) by
      rw [show (p ^ e : ℕ) = p * p ^ (e - 1) by rw [← pow_succ', Nat.sub_add_cancel he]]
      push_cast; field_simp [hp'], stdExp_intCast]
  rw [hpow, sub_self, zero_div]

private lemma derivative_ne_zero_of_prim {p K : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf0 : f.coeff 0 = 0) (hfdeg : f.natDegree ≤ K) (hfprim : ∃ j, ¬ (p : ℤ) ∣ f.coeff j) :
    f.derivative ≠ 0 ∧ p ^ polyContentVal p f.derivative ≤ K := by
  obtain ⟨j, hj⟩ := hfprim
  have hj_pos : 1 ≤ j := by
    rcases eq_or_ne j 0 with rfl | _; · exact (hj (hf0 ▸ dvd_zero _)).elim
    omega
  have hj_le : j ≤ K := by
    by_contra hlt; push Not at hlt
    exact hj (by rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hfdeg hlt)]; exact dvd_zero _)
  have hcoeff : f.derivative.coeff (j - 1) = (j : ℤ) * f.coeff j := by
    rw [coeff_derivative, show j - 1 + 1 = j by omega]
    have hj1 : ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) := by omega
    rw [hj1, mul_comm]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have := congrArg (fun P : ℤ[X] ↦ P.coeff (j - 1)) h0
    rw [hcoeff, coeff_zero] at this
    rcases mul_eq_zero.mp this with hj0 | hfj0
    · exact (by omega : j ≠ 0) (Nat.cast_eq_zero.mp hj0)
    · exact hj (hfj0 ▸ dvd_zero _)
  · have hdvd := polyContentVal_dvd p f.derivative (j - 1)
    rw [hcoeff, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hdvd
    have hcop := ((hp.coprime_iff_not_dvd).mpr fun h ↦ hj (Int.natCast_dvd.mpr h)).pow_left
      (polyContentVal p f.derivative)
    exact (Nat.le_of_dvd hj_pos (hcop.dvd_of_dvd_mul_right hdvd)).trans hj_le

private lemma polySum_prime_pow_filter_roots {p h : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hh : 2 * polyContentVal p f.derivative + 2 ≤ h) :
    polySum (p ^ h) f =
      ∑ μ₀ ∈ (Finset.range p).filter (fun μ₀ : ℕ ↦ (p : ℤ) ∣ (primDeriv p f).eval (μ₀ : ℤ)),
        ∑ v ∈ Finset.range (p ^ (h - 1)),
          stdExp (((f.eval ((μ₀ : ℤ) + (p : ℤ) * (v : ℤ)) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) := by
  set t := polyContentVal p f.derivative
  set g := primDeriv p f
  have hfg : C ((p ^ t : ℕ) : ℤ) * g = f.derivative :=
    C_mul_divIntPoly (polyContentVal_dvd p f.derivative)
  have hsplit1 : p ^ h = p ^ (h - t - 1) * p ^ (t + 1) := by rw [← pow_add]; congr 1; omega
  have hsplit2 : p ^ h = p * p ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  have hstep1 : polySum (p ^ h) f =
      ∑ u ∈ (Finset.range (p ^ h)).filter (fun u : ℕ ↦ (p : ℤ) ∣ g.eval (u : ℤ)),
        stdExp (((f.eval (u : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) := by
    rw [polySum, hsplit1, Finset.sum_filter, sum_range_mul_eq, sum_range_mul_eq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpd : (p : ℤ) ∣ ((p ^ (h - t - 1) : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : h - t - 1 ≠ 0)
    by_cases hy : (p : ℤ) ∣ g.eval (y : ℤ)
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz : (p : ℤ) ∣ g.eval ((y + p ^ (h - t - 1) * z : ℕ) : ℤ) := by
        push_cast; exact (dvd_eval_add_mul_iff g hpd y z).mpr hy
      simp only [hz, ↓reduceIte]
    · have h0sum : (∑ z ∈ Finset.range (p ^ (t + 1)),
          if (p : ℤ) ∣ g.eval ((y + p ^ (h - t - 1) * z : ℕ) : ℤ) then
            stdExp (((f.eval ((y + p ^ (h - t - 1) * z : ℕ) : ℤ) : ℤ) : ℝ) /
              ((p ^ (h - t - 1) * p ^ (t + 1) : ℕ) : ℝ))
          else 0) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ ite_eq_right_iff.mpr fun h' ↦
          (hy ((dvd_eval_add_mul_iff g hpd y z).mp (by simpa using h'))).elim
      rw [h0sum, ← hsplit1]
      have hterm : ∀ z ∈ Finset.range (p ^ (t + 1)),
          stdExp (((f.eval ((y + p ^ (h - t - 1) * z : ℕ) : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) =
            stdExp (((f.eval (y : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) *
              stdExp (((g.eval (y : ℤ) : ℤ) : ℝ) * (z : ℝ) / (p : ℝ)) := fun z _ ↦ by
        set w : ℤ := ((p ^ (h - t - 1) : ℕ) : ℤ) * (z : ℤ)
        have hph_w2 : ((p ^ h : ℕ) : ℤ) ∣ w ^ 2 := by
          have hpow : p ^ h ∣ (p ^ (h - t - 1)) ^ 2 := by
            rw [← pow_mul]; exact pow_dvd_pow p (by omega)
          have hpow' : ((p ^ h : ℕ) : ℤ) ∣ ((p ^ (h - t - 1) : ℕ) : ℤ) ^ 2 := by
            exact_mod_cast hpow
          exact hpow'.trans (by rw [mul_pow]; exact dvd_mul_right _ _)
        have hfeq : f.eval (y : ℤ) + f.derivative.eval (y : ℤ) * w =
            f.eval (y : ℤ) + ((p ^ (h - 1) : ℕ) : ℤ) * (g.eval (y : ℤ) * (z : ℤ)) := by
          rw [← hfg, eval_mul, eval_C]
          have hpow : ((p ^ t : ℕ) : ℤ) * ((p ^ (h - t - 1) : ℕ) : ℤ) =
              ((p ^ (h - 1) : ℕ) : ℤ) := by
            exact_mod_cast (show p ^ t * p ^ (h - t - 1) = p ^ (h - 1) by
              rw [← pow_add]; congr 1; omega)
          dsimp only [w]
          rw [show ((p ^ t : ℕ) : ℤ) * g.eval (y : ℤ) * (((p ^ (h - t - 1) : ℕ) : ℤ) * z) =
            (((p ^ t : ℕ) : ℤ) * ((p ^ (h - t - 1) : ℕ) : ℤ)) * (g.eval (y : ℤ) * z) by ring,
            hpow]
        have hsub : ((p ^ h : ℕ) : ℤ) ∣
            f.eval ((y + p ^ (h - t - 1) * z : ℕ) : ℤ) -
              (f.eval (y : ℤ) + ((p ^ (h - 1) : ℕ) : ℤ) * (g.eval (y : ℤ) * (z : ℤ))) := by
          rw [← hfeq]
          have hcast : ((y + p ^ (h - t - 1) * z : ℕ) : ℤ) = (y : ℤ) + w := by
            dsimp only [w]; push_cast; ring
          rw [hcast]
          exact hph_w2.trans (poly_eval_add_sub_dvd_sq f (y : ℤ) w)
        rw [stdExp_div_eq_of_dvd_sub (pow_ne_zero h hp.ne_zero) hsub,
          Int.cast_add, add_div, stdExp_add]
        congr 1
        rw [show (p ^ h : ℕ) = p ^ (h - 1) * p by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        push_cast; congr 1
        have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hp', pow_ne_zero (h - 1) hp']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_range_stdExp_div_eq_zero hp (by omega) hy, mul_zero]
  rw [hstep1, Finset.sum_filter, hsplit2, sum_range_mul_eq, ← hsplit2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
  by_cases hμ : (p : ℤ) ∣ g.eval (μ₀ : ℤ)
  · simp only [hμ, ↓reduceIte]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv : (p : ℤ) ∣ g.eval ((μ₀ + p * v : ℕ) : ℤ) := by
      push_cast; exact (dvd_eval_add_mul_iff g dvd_rfl μ₀ v).mpr hμ
    simp only [hv, ↓reduceIte]; push_cast; rfl
  · simp only [hμ, ↓reduceIte]
    exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h' ↦
      (hμ ((dvd_eval_add_mul_iff g dvd_rfl μ₀ v).mp (by simpa using h'))).elim

private lemma shiftedPoly_val_bounds {p K : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf0 : f.coeff 0 = 0) (hfdeg : f.natDegree ≤ K) (hfprim : ∃ j, ¬ (p : ℤ) ∣ f.coeff j)
    {μ₀ : ℕ} (hμ : (p : ℤ) ∣ (primDeriv p f).eval (μ₀ : ℤ)) :
    let F := f.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ))
    let σ := polyContentVal p F
    let hμPoly := divIntPoly F ((p ^ σ : ℕ) : ℤ)
    F ≠ 0 ∧ 2 ≤ σ ∧ σ ≤ K ∧ hμPoly.coeff 0 = 0 ∧ hμPoly.natDegree ≤ K ∧
      (∃ j, ¬ (p : ℤ) ∣ hμPoly.coeff j) := by
  have : Fact p.Prime := ⟨hp⟩
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set F := f.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ))
  set Q := f.comp (C (μ₀ : ℤ) + X)
  have hFQ : F = Q.comp (C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ)) := by
    simp only [F, Q, comp_assoc, add_comp, C_comp, X_comp]
  have hF0 : F.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simp [F]
  have hF_pos : ∀ j, 1 ≤ j → F.coeff j = Q.coeff j * (p : ℤ) ^ j := fun j hj ↦ by
    rw [hFQ, coeff_sub, coeff_comp_C_mul_X, coeff_C_of_ne_zero (by omega), sub_zero]
  have hFdeg : F.natDegree ≤ K := by
    have hlin : (C (μ₀ : ℤ) + C (p : ℤ) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hfdeg hlin).trans (by simp))
  have hfbar_ne : f.map φ ≠ 0 := map_intCast_ne_zero_of_prim hfprim
  set d := (f.map φ).natDegree
  have hd_pos : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    have hconst := eq_C_of_natDegree_eq_zero hd0
    rw [coeff_map, hf0, map_zero, map_zero] at hconst; exact hfbar_ne hconst
  have hQbar_deg : (Q.map φ).natDegree = d := by
    rw [show Q.map φ = (f.map φ).comp (C (μ₀ : ZMod p) + X) by simp [Q, Polynomial.map_comp, φ],
      natDegree_comp, add_comm, natDegree_X_add_C, mul_one]
  have hQbar_ne : Q.map φ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQbar_deg; omega
  have hQd_ndvd : ¬ (p : ℤ) ∣ Q.coeff d := fun hdvd ↦
    leadingCoeff_ne_zero.mpr hQbar_ne (by
      rw [leadingCoeff, hQbar_deg, coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd)
  have hFd_ndvd : ¬ ((p ^ (d + 1) : ℕ) : ℤ) ∣ F.coeff d := by
    rw [hF_pos d hd_pos]; rintro ⟨r, hr⟩; rw [pow_succ, Nat.cast_mul] at hr
    exact hQd_ndvd ⟨r, mul_left_cancel₀ (a := ((p ^ d : ℕ) : ℤ))
      (by exact_mod_cast pow_ne_zero d hp.ne_zero) (by push_cast at hr ⊢; linarith)⟩
  have hF_ne : F ≠ 0 := fun h0 ↦ hFd_ndvd (by rw [h0, coeff_zero]; exact dvd_zero _)
  have hσ_le_K : polyContentVal p F ≤ K := by
    refine le_trans (b := d) ?_ ((natDegree_map_le (f := φ)).trans hfdeg)
    by_contra hgt; push Not at hgt
    have hpow : ((p ^ (d + 1) : ℕ) : ℤ) ∣ ((p ^ polyContentVal p F : ℕ) : ℤ) := by
      exact_mod_cast pow_dvd_pow p (by omega : d + 1 ≤ polyContentVal p F)
    exact hFd_ndvd (hpow.trans (polyContentVal_dvd p F d))
  have h2_le_σ : 2 ≤ polyContentVal p F := by
    refine le_polyContentVal hp hF_ne fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0; · rw [hF0]; exact dvd_zero _
    rcases eq_or_ne j 1 with rfl | hj1
    · set t := polyContentVal p f.derivative
      set g := primDeriv p f
      have hfg : C ((p ^ t : ℕ) : ℤ) * g = f.derivative :=
        C_mul_divIntPoly (polyContentVal_dvd p f.derivative)
      have hFderiv : F.derivative = C ((p ^ (t + 1) : ℕ) : ℤ) *
          g.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) := by
        have h0 : F.derivative = C (p : ℤ) * f.derivative.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) := by
          simp only [F, derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add,
            derivative_mul, derivative_X, zero_add, zero_mul, mul_one]
        rw [h0, ← hfg, mul_comp, C_comp, pow_succ, Nat.cast_mul, map_mul]; ring
      have h1 : F.coeff 1 = ((p ^ (t + 1) : ℕ) : ℤ) * g.eval (μ₀ : ℤ) := by
        rw [show F.coeff 1 = F.derivative.eval 0 by
          rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp,
          hFderiv, eval_mul, eval_C, eval_comp]
        simp
      rw [h1]
      exact (show ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (t + 1) : ℕ) : ℤ) * (p : ℤ)
        by rw [← Nat.cast_mul, ← pow_succ]; exact_mod_cast pow_dvd_pow p (by omega)).trans
        (mul_dvd_mul_left _ hμ)
    · rw [hF_pos j (by omega)]
      exact dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow p (by omega : 2 ≤ j)) _
  exact ⟨hF_ne, h2_le_σ, hσ_le_K, by rw [coeff_divIntPoly, hF0, Int.zero_ediv],
    (natDegree_divIntPoly_le F _).trans hFdeg, exists_not_dvd_divIntPoly_content hp hF_ne⟩

private lemma rootCount_shiftedPoly_le {p K : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf0 : f.coeff 0 = 0) (hfdeg : f.natDegree ≤ K) (hfprim : ∃ j, ¬ (p : ℤ) ∣ f.coeff j)
    {μ₀ : ℕ} (hμ : (p : ℤ) ∣ (primDeriv p f).eval (μ₀ : ℤ)) :
    let F := f.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ))
    rootCount p (divIntPoly F ((p ^ polyContentVal p F : ℕ) : ℤ)) ≤
      ((primDeriv p f).map (Int.castRingHom (ZMod p))).rootMultiplicity (μ₀ : ZMod p) := by
  have hp : p.Prime := Fact.out
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set F := f.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ))
  set σ := polyContentVal p F
  set hμPoly := divIntPoly F ((p ^ σ : ℕ) : ℤ)
  obtain ⟨hF_ne, -, -, hh0, hhdeg, hhprim⟩ := shiftedPoly_val_bounds hp hf0 hfdeg hfprim hμ
  set t := polyContentVal p f.derivative
  set g := primDeriv p f
  have hfderiv_ne := (derivative_ne_zero_of_prim hp hf0 hfdeg hfprim).1
  have hgbar_ne := map_intCast_ne_zero_of_prim (exists_not_dvd_divIntPoly_content hp hfderiv_ne)
  set mμ := (g.map φ).rootMultiplicity (μ₀ : ZMod p)
  obtain ⟨r, hr_eq, hr_ndvd⟩ :=
    (g.map φ).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hgbar_ne (μ₀ : ZMod p)
  set q := g.comp (C (μ₀ : ℤ) + X)
  set G := g.comp (C (μ₀ : ℤ) + C (p : ℤ) * X)
  have hG_coeff : ∀ j, G.coeff j = q.coeff j * (p : ℤ) ^ j := fun j ↦ by
    rw [show G = q.comp (C (p : ℤ) * X) by simp only [G, q, comp_assoc, add_comp, C_comp, X_comp],
      coeff_comp_C_mul_X]
  have hq_ndvd : ¬ (p : ℤ) ∣ q.coeff mμ := fun hdvd ↦ by
    have h0 : (q.map φ).coeff mμ = 0 := by
      rw [coeff_map]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have hqbar : q.map φ = X ^ mμ * r.comp (C (μ₀ : ZMod p) + X) := by
      rw [show q.map φ = (g.map φ).comp (C (μ₀ : ZMod p) + X) by simp [q, Polynomial.map_comp, φ],
        hr_eq, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_left]
    rw [hqbar, coeff_X_pow_mul'] at h0
    simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_eval_zero, eval_comp,
      eval_add, eval_C, eval_X, add_zero] at h0
    exact hr_ndvd (dvd_iff_isRoot.mpr h0)
  have hGm_ndvd : ¬ ((p ^ (mμ + 1) : ℕ) : ℤ) ∣ G.coeff mμ := by
    rw [hG_coeff mμ]; rintro ⟨k, hk⟩; rw [pow_succ, Nat.cast_mul] at hk
    exact hq_ndvd ⟨k, mul_left_cancel₀ (a := ((p ^ mμ : ℕ) : ℤ))
      (by exact_mod_cast pow_ne_zero mμ hp.ne_zero) (by push_cast at hk ⊢; linarith)⟩
  have hG_ne : G ≠ 0 := fun h0 ↦ hGm_ndvd (by rw [h0, coeff_zero]; exact dvd_zero _)
  set sμ := polyContentVal p G
  have hsμ_le : sμ ≤ mμ := by
    by_contra hgt; push Not at hgt
    have hpow : ((p ^ (mμ + 1) : ℕ) : ℤ) ∣ ((p ^ sμ : ℕ) : ℤ) := by
      exact_mod_cast pow_dvd_pow p (by omega : mμ + 1 ≤ sμ)
    exact hGm_ndvd (hpow.trans (polyContentVal_dvd p G mμ))
  set Gtilde := divIntPoly G ((p ^ sμ : ℕ) : ℤ)
  have hFderiv : F.derivative = C ((p ^ (t + 1) : ℕ) : ℤ) * G := by
    have hfg : C ((p ^ t : ℕ) : ℤ) * g = f.derivative :=
      C_mul_divIntPoly (polyContentVal_dvd p f.derivative)
    have h1 : F.derivative = C (p : ℤ) * f.derivative.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) := by
      simp only [F, derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add,
        derivative_mul, derivative_X, zero_add, zero_mul, mul_one]
    rw [h1, ← hfg, mul_comp, C_comp, pow_succ, Nat.cast_mul, map_mul]
    dsimp only [G]; ring
  set tμ := polyContentVal p hμPoly.derivative
  set gμ := primDeriv p hμPoly
  have hgμ_eq : gμ = Gtilde := (eq_of_C_pow_mul_eq_of_prim hp
    (exists_not_dvd_divIntPoly_content hp (derivative_ne_zero_of_prim hp hh0 hhdeg hhprim).1)
    (exists_not_dvd_divIntPoly_content hp hG_ne) <| by
    have hF_eq : C ((p ^ σ : ℕ) : ℤ) * hμPoly = F := C_mul_divIntPoly (polyContentVal_dvd p F)
    have hhd : C ((p ^ tμ : ℕ) : ℤ) * gμ = hμPoly.derivative :=
      C_mul_divIntPoly (polyContentVal_dvd p hμPoly.derivative)
    have hG_eq : C ((p ^ sμ : ℕ) : ℤ) * Gtilde = G := C_mul_divIntPoly (polyContentVal_dvd p G)
    calc C ((p ^ (σ + tμ) : ℕ) : ℤ) * gμ
        = C ((p ^ σ : ℕ) : ℤ) * (C ((p ^ tμ : ℕ) : ℤ) * gμ) := by
          rw [pow_add, Nat.cast_mul, map_mul, mul_assoc]
      _ = F.derivative := by rw [hhd, ← hF_eq, derivative_C_mul]
      _ = C ((p ^ (t + 1) : ℕ) : ℤ) * (C ((p ^ sμ : ℕ) : ℤ) * Gtilde) := by rw [hFderiv, hG_eq]
      _ = C ((p ^ (t + 1 + sμ) : ℕ) : ℤ) * Gtilde := by
          rw [pow_add (p) (t + 1) sμ, Nat.cast_mul, map_mul, mul_assoc]).2
  change (gμ.map φ).roots.card ≤ mμ
  refine (card_roots' (gμ.map φ)).trans (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
  rw [hgμ_eq, coeff_map]; dsimp only [φ]
  rw [Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hps : ((p ^ (sμ + 1) : ℕ) : ℤ) ∣ G.coeff j := by
    rw [hG_coeff j]
    exact dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow p (by omega : sμ + 1 ≤ j)) _
  rcases hps with ⟨k, hk⟩
  rw [show G.coeff j = ((p ^ sμ : ℕ) : ℤ) * Gtilde.coeff j by
    rw [coeff_divIntPoly, Int.mul_ediv_cancel' (polyContentVal_dvd p G j)],
    pow_succ, Nat.cast_mul] at hk
  exact ⟨k, mul_left_cancel₀ (a := ((p ^ sμ : ℕ) : ℤ))
    (by exact_mod_cast pow_ne_zero sμ hp.ne_zero) (by linarith)⟩

private lemma sum_rootMultiplicity_eq_rootCount {p : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hfderiv_ne : f.derivative ≠ 0) :
    (∑ μ₀ ∈ (Finset.range p).filter (fun μ₀ : ℕ ↦ (p : ℤ) ∣ (primDeriv p f).eval (μ₀ : ℤ)),
      ((primDeriv p f).map (Int.castRingHom (ZMod p))).rootMultiplicity (μ₀ : ZMod p)) =
      rootCount p f := by
  have hp : p.Prime := Fact.out
  classical
  set g := primDeriv p f
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hgbar_ne : g.map φ ≠ 0 :=
    map_intCast_ne_zero_of_prim (exists_not_dvd_divIntPoly_content hp hfderiv_ne)
  have hbij : (∑ μ₀ ∈ (Finset.range p).filter (fun μ₀ : ℕ ↦ (p : ℤ) ∣ g.eval (μ₀ : ℤ)),
      (g.map φ).rootMultiplicity (μ₀ : ZMod p)) =
      ∑ μ ∈ (g.map φ).roots.toFinset, (g.map φ).roots.count μ := by
    refine Finset.sum_bij (fun μ₀ _ ↦ (μ₀ : ZMod p)) ?_ ?_ ?_ (fun _ _ ↦ (count_roots _).symm)
    · intro μ₀ hμ₀
      rw [Multiset.mem_toFinset, mem_roots hgbar_ne, IsRoot,
        show (μ₀ : ZMod p) = φ (μ₀ : ℤ) by simp [φ], eval_map_apply]
      dsimp only [φ]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Finset.mem_filter.mp hμ₀).2
    · intro μ₁ h₁ μ₂ h₂ heq
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1)] at hv
    · intro μ hμ
      refine ⟨μ.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr μ.val_lt, ?_⟩,
        ZMod.natCast_zmod_val μ⟩
      rw [Multiset.mem_toFinset, mem_roots hgbar_ne, IsRoot,
        show μ = φ (μ.val : ℤ) by simp [φ], eval_map_apply] at hμ
      dsimp only [φ] at hμ
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hμ
  rw [hbij, Multiset.toFinset_sum_count_eq]; rfl

private lemma norm_shifted_fiber_eq (p h μ₀ : ℕ) (f : ℤ[X]) :
    let F := f.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ))
    let σ := polyContentVal p F
    let hμPoly := divIntPoly F ((p ^ σ : ℕ) : ℤ)
    ‖∑ v ∈ Finset.range (p ^ (h - 1)),
        stdExp (((f.eval ((μ₀ : ℤ) + (p : ℤ) * (v : ℤ)) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ))‖ =
      ‖∑ v ∈ Finset.range (p ^ (h - 1)),
        stdExp (((((p ^ σ : ℕ) : ℤ) * hμPoly.eval (v : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ))‖ := by
  set F := f.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ))
  set σ := polyContentVal p F
  set hμPoly := divIntPoly F ((p ^ σ : ℕ) : ℤ)
  have hF_eq : C ((p ^ σ : ℕ) : ℤ) * hμPoly = F := C_mul_divIntPoly (polyContentVal_dvd p F)
  have hterm : ∀ v ∈ Finset.range (p ^ (h - 1)),
      stdExp (((f.eval ((μ₀ : ℤ) + (p : ℤ) * (v : ℤ)) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) =
        stdExp (((f.eval (μ₀ : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) *
          stdExp (((((p ^ σ : ℕ) : ℤ) * hμPoly.eval (v : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) := by
    intro v _
    have hfv : f.eval ((μ₀ : ℤ) + (p : ℤ) * (v : ℤ)) =
        f.eval (μ₀ : ℤ) + ((p ^ σ : ℕ) : ℤ) * hμPoly.eval (v : ℤ) := by
      have h1 : F.eval (v : ℤ) = ((p ^ σ : ℕ) : ℤ) * hμPoly.eval (v : ℤ) := by
        rw [← hF_eq, eval_mul, eval_C]
      have h2 : F.eval (v : ℤ) =
          f.eval ((μ₀ : ℤ) + (p : ℤ) * (v : ℤ)) - f.eval (μ₀ : ℤ) := by simp [F, eval_comp]
      linarith
    rw [hfv]; push_cast; rw [add_div, stdExp_add]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_mul, norm_stdExp, one_mul]

private lemma norm_polySum_prime_pow_le_ind {K p : ℕ} (hK : 2 ≤ K) [Fact p.Prime] :
    ∀ h : ℕ, 1 ≤ h → ∀ f : ℤ[X], f.coeff 0 = 0 → f.natDegree ≤ K →
      (∃ j, ¬ (p : ℤ) ∣ f.coeff j) →
      ‖polySum (p ^ h) f‖ ≤
        ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (max 1 (rootCount p f) : ℝ) *
          ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
  have hp : p.Prime := Fact.out
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro hh f hf0 hfdeg hfprim
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hCK_pos : (0 : ℝ) < (K : ℝ) ^ 3 + (K : ℝ) + 1 := by positivity
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hmax1 : (1 : ℝ) ≤ (max 1 (rootCount p f) : ℝ) := by exact_mod_cast le_max_left 1 _
    rcases eq_or_ne h 1 with rfl | hh1
    · have hprim_coeff : ¬ ∀ k : Fin K, (p : ℤ) ∣ coeffOfPoly K f k := fun hall ↦ by
        obtain ⟨j, hj⟩ := hfprim
        rcases eq_or_ne j 0 with rfl | _; · exact hj (hf0 ▸ dvd_zero _)
        by_cases hjK : j ≤ K
        · have hk := hall ⟨j - 1, by omega⟩
          exact hj (by simpa [coeffOfPoly, Nat.sub_add_cancel (by omega : 1 ≤ j)] using hk)
        · exact hj (by rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hfdeg (by omega))]; simp)
      have hweil := norm_completePolyModSum_prime_le hK hp (coeffOfPoly K f) hprim_coeff
      rw [completePolyModSum_eq_polySum, polyOfCoeff_coeffOfPoly hf0 hfdeg] at hweil
      rw [pow_one]
      have hK3_nn : (0 : ℝ) ≤ (K : ℝ) ^ 3 := by positivity
      exact hweil.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    set t := polyContentVal p f.derivative
    obtain ⟨hfderiv_ne, hpt_le_K⟩ := derivative_ne_zero_of_prim hp hf0 hfdeg hfprim
    by_cases hsmall : h ≤ 2 * t + 1
    · have hp_le_K : p ≤ K :=
        (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ t) : p ≤ p ^ t).trans hpt_le_K
      have hph_le : p ^ h ≤ K ^ 3 := by
        calc p ^ h ≤ p ^ (2 * t + 1) := Nat.pow_le_pow_right hp.pos hsmall
          _ = (p ^ t) ^ 2 * p := by rw [pow_succ, mul_comm 2 t, pow_mul]
          _ ≤ K ^ 2 * K := Nat.mul_le_mul (Nat.pow_le_pow_left hpt_le_K 2) hp_le_K
          _ = K ^ 3 := by ring
      have hge1 : (1 : ℝ) ≤ ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow h p hp.pos)
          (by have := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K) : (1 : ℝ) ≤ K)
                hK_pos.le
              linarith)
      have hK3 : ((p ^ h : ℕ) : ℝ) ≤ ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (max 1 (rootCount p f) : ℝ) := by
        have : ((p ^ h : ℕ) : ℝ) ≤ (K : ℝ) ^ 3 := by exact_mod_cast hph_le
        nlinarith
      exact (norm_polySum_le (p ^ h) f).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hge1 (by positivity : (0 : ℝ) ≤
          ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (max 1 (rootCount p f) : ℝ))])
    · push Not at hsmall
      rw [polySum_prime_pow_filter_roots hp (by omega)]
      set g := primDeriv p f
      set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
      set R := (Finset.range p).filter (fun μ₀ : ℕ ↦ (p : ℤ) ∣ g.eval (μ₀ : ℤ))
      have hgbar_ne : g.map φ ≠ 0 :=
        map_intCast_ne_zero_of_prim (exists_not_dvd_divIntPoly_content hp hfderiv_ne)
      have hfiber : ∀ μ₀ ∈ R,
          ‖∑ v ∈ Finset.range (p ^ (h - 1)),
              stdExp (((f.eval ((μ₀ : ℤ) + (p : ℤ) * (v : ℤ)) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ))‖ ≤
            ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (((g.map φ).rootMultiplicity (μ₀ : ZMod p) : ℕ) : ℝ) *
              ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
        intro μ₀ hμ₀
        have hμ_dvd : (p : ℤ) ∣ g.eval (μ₀ : ℤ) := (Finset.mem_filter.mp hμ₀).2
        obtain ⟨-, h2σ, hσK, hh0, hhdeg, hhprim⟩ :=
          shiftedPoly_val_bounds hp hf0 hfdeg hfprim hμ_dvd
        have hroot_le := rootCount_shiftedPoly_le hf0 hfdeg hfprim hμ_dvd
        set F := f.comp (C (μ₀ : ℤ) + C (p : ℤ) * X) - C (f.eval (μ₀ : ℤ))
        set σ := polyContentVal p F
        set hμPoly := divIntPoly F ((p ^ σ : ℕ) : ℤ)
        set mμ := (g.map φ).rootMultiplicity (μ₀ : ZMod p)
        have hmμ_pos : 1 ≤ mμ := by
          have hroot : (g.map φ).IsRoot (μ₀ : ZMod p) := by
            rw [IsRoot, show (μ₀ : ZMod p) = φ (μ₀ : ℤ) by simp [φ], eval_map_apply]
            dsimp only [φ]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hμ_dvd
          exact Nat.pos_of_ne_zero ((rootMultiplicity_pos hgbar_ne).mpr hroot).ne'
        rw [norm_shifted_fiber_eq p h μ₀ f]
        by_cases hleσ : h ≤ σ
        · have htriv : ‖∑ v ∈ Finset.range (p ^ (h - 1)),
              stdExp (((((p ^ σ : ℕ) : ℤ) * hμPoly.eval (v : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ))‖ ≤
                ((p ^ (h - 1) : ℕ) : ℝ) := (norm_sum_le _ _).trans (by simp)
          have hpow_le : ((p ^ (h - 1) : ℕ) : ℝ) ≤ ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (h - 1),
              ← Real.rpow_natCast (p : ℝ) h, ← Real.rpow_mul hp_pos.le]
            refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
            rw [Nat.cast_sub hh, Nat.cast_one]
            have : (h : ℝ) / (K : ℝ) ≤ 1 :=
              (div_le_one hK_pos).mpr (by exact_mod_cast hleσ.trans hσK)
            linarith [show (h : ℝ) * (1 - 1 / (K : ℝ)) = (h : ℝ) - (h : ℝ) / (K : ℝ) by ring]
          have hCge : (1 : ℝ) ≤ ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (mμ : ℝ) := by
            have : (1 : ℝ) ≤ (mμ : ℝ) := by exact_mod_cast hmμ_pos
            have : (0 : ℝ) ≤ (K : ℝ) ^ 3 + (K : ℝ) := by positivity
            nlinarith
          exact (htriv.trans hpow_le).trans
            (by simpa using mul_le_mul_of_nonneg_right hCge (by positivity :
              (0 : ℝ) ≤ ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ))))
        · push Not at hleσ
          set h' := h - σ
          have hfact : ∑ v ∈ Finset.range (p ^ (h - 1)),
              stdExp (((((p ^ σ : ℕ) : ℤ) * hμPoly.eval (v : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) =
                ((p ^ (σ - 1) : ℕ) : ℂ) * polySum (p ^ h') hμPoly := by
            have hdiv : ∀ v : ℕ,
                (((((p ^ σ : ℕ) : ℤ) * hμPoly.eval (v : ℤ) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ)) =
                  ((hμPoly.eval (v : ℤ) : ℤ) : ℝ) / ((p ^ h' : ℕ) : ℝ) := fun v ↦ by
              rw [show (p ^ h : ℕ) = p ^ σ * p ^ h' by rw [← pow_add]; congr 1; omega]
              push_cast
              rw [mul_div_mul_left _ _ (pow_ne_zero σ (Nat.cast_ne_zero.mpr hp.ne_zero))]
            simp_rw [hdiv]
            rw [show p ^ (h - 1) = p ^ h' * p ^ (σ - 1) by rw [← pow_add]; congr 1; omega]
            exact sum_range_mul_stdExp_poly (pow_ne_zero h' hp.ne_zero) hμPoly
          rw [hfact, norm_mul, Complex.norm_natCast]
          have hih := ih h' (by omega) (by omega) hμPoly hh0 hhdeg hhprim
          have hpow_comb : ((p ^ (σ - 1) : ℕ) : ℝ) * ((p ^ h' : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) ≤
              ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (σ - 1),
              ← Real.rpow_natCast (p : ℝ) h', ← Real.rpow_natCast (p : ℝ) h,
              ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
            refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
            rw [Nat.cast_sub (by omega : 1 ≤ σ), Nat.cast_one, Nat.cast_sub hleσ.le]
            have : (σ : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hσK)
            linarith [show (σ : ℝ) - 1 + ((h : ℝ) - (σ : ℝ)) * (1 - 1 / (K : ℝ)) =
              (h : ℝ) * (1 - 1 / (K : ℝ)) + ((σ : ℝ) / (K : ℝ) - 1) by ring]
          calc ((p ^ (σ - 1) : ℕ) : ℝ) * ‖polySum (p ^ h') hμPoly‖
              ≤ ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (max 1 (rootCount p hμPoly) : ℝ) *
                  (((p ^ (σ - 1) : ℕ) : ℝ) * ((p ^ h' : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ))) := by
                have := mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg (p ^ (σ - 1)))
                linarith
            _ ≤ ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (mμ : ℝ) *
                  ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast max_le hmμ_pos hroot_le) hCK_pos.le)
                  hpow_comb (by positivity) (by positivity)
      calc ‖∑ μ₀ ∈ R, ∑ v ∈ Finset.range (p ^ (h - 1)),
              stdExp (((f.eval ((μ₀ : ℤ) + (p : ℤ) * (v : ℤ)) : ℤ) : ℝ) / ((p ^ h : ℕ) : ℝ))‖
          ≤ ∑ μ₀ ∈ R, ((K : ℝ) ^ 3 + (K : ℝ) + 1) *
              (((g.map φ).rootMultiplicity (μ₀ : ZMod p) : ℕ) : ℝ) *
              ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hfiber)
        _ = ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (rootCount p f : ℝ) *
              ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum,
              sum_rootMultiplicity_eq_rootCount hfderiv_ne]
        _ ≤ ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (max 1 (rootCount p f) : ℝ) *
              ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right 1 _) hCK_pos.le)
              (by positivity)

end PrimePowerInduction

/-- Explicit prime-power Hua constant $C_0(K) = (K^3 + K + 1) K$. -/
def huaPrimePowConst (K : ℕ) : ℝ :=
  (((K ^ 3 + K + 1) * K : ℕ) : ℝ)

/-- Definitional expansion of `CircleMethod.huaPrimePowConst`. -/
theorem huaPrimePowConst_def (K : ℕ) :
    huaPrimePowConst K = (((K ^ 3 + K + 1) * K : ℕ) : ℝ) := rfl

/-- For every `K ≥ 1`, `CircleMethod.huaPrimePowConst K ≥ 1`. -/
theorem one_le_huaPrimePowConst {K : ℕ} (hK : 1 ≤ K) : 1 ≤ huaPrimePowConst K := by
  rw [huaPrimePowConst_def]
  exact_mod_cast Nat.mul_pos (by omega : 0 < K ^ 3 + K + 1) hK

/-- Hua's prime-power bound for primitive tuples: for every `K ≥ 2`, prime `p`, `h ≥ 1`, and
`a : Fin K → ℤ` not all divisible by `p`,
$\|S(p^h; a)\| \le C_0(K)\, (p^h)^{1 - 1/K}$. -/
theorem norm_completePolyModSum_prime_pow_le {K p h : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hh : 1 ≤ h) (a : Fin K → ℤ) (hprim : ¬ ∀ k : Fin K, (p : ℤ) ∣ a k) :
    ‖completePolyModSum K (p ^ h) a‖ ≤
      huaPrimePowConst K * ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set f := polyOfCoeff a
  have hfprim : ∃ j, ¬ (p : ℤ) ∣ f.coeff j := by
    push Not at hprim; obtain ⟨k, hk⟩ := hprim
    exact ⟨k.val + 1, by rwa [coeff_polyOfCoeff_succ]⟩
  have hrc : rootCount p f ≤ K :=
    (Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((natDegree_divIntPoly_le _ _).trans ((Polynomial.natDegree_derivative_le _).trans
        ((Nat.sub_le _ _).trans (natDegree_polyOfCoeff_le a)))))
  rw [completePolyModSum_eq_polySum, huaPrimePowConst_def]
  calc ‖polySum (p ^ h) f‖
      ≤ ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (max 1 (rootCount p f) : ℝ) *
          ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) :=
        norm_polySum_prime_pow_le_ind hK h hh f (coeff_polyOfCoeff_zero a)
          (natDegree_polyOfCoeff_le a) hfprim
    _ ≤ (((K ^ 3 + K + 1) * K : ℕ) : ℝ) * ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
        rw [show (((K ^ 3 + K + 1) * K : ℕ) : ℝ) = ((K : ℝ) ^ 3 + (K : ℝ) + 1) * (K : ℝ) by
          push_cast; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast max_le (by omega : 1 ≤ K) hrc) (by positivity)) (by positivity)

/-- Hua's prime-power bound for arbitrary coefficient tuples: for every `K ≥ 2`, prime `p`,
`h : ℕ`, and `a : Fin K → ℤ`,
$\|S(p^h; a)\| \le C_0(K)\, \gcd(p^h, a)^{1/K}\, (p^h)^{1 - 1/K}$. -/
theorem norm_completePolyModSum_prime_pow_le_gcd {K p : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (h : ℕ) (a : Fin K → ℤ) :
    ‖completePolyModSum K (p ^ h) a‖ ≤
      huaPrimePowConst K * (Nat.tupleGcd (p ^ h) a : ℝ) ^ (1 / (K : ℝ)) *
        ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
  obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.tupleGcd_dvd_left (p ^ h) a)
  rw [he_eq]
  rcases eq_or_lt_of_le he_le with heh | he_lt
  · rw [heh]
    have hpow : ((p ^ h : ℕ) : ℝ) ^ (1 / (K : ℝ)) * ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) =
        ((p ^ h : ℕ) : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (pow_pos hp.pos h)), add_sub_cancel, Real.rpow_one]
    calc ‖completePolyModSum K (p ^ h) a‖ ≤ ((p ^ h : ℕ) : ℝ) := norm_completePolyModSum_le K _ a
      _ ≤ huaPrimePowConst K * ((p ^ h : ℕ) : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_huaPrimePowConst (by omega))
      _ = huaPrimePowConst K * ((p ^ h : ℕ) : ℝ) ^ (1 / (K : ℝ)) *
            ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by rw [mul_assoc, hpow]
  · set h' := h - e
    set a' : Fin K → ℤ := fun k ↦ a k / ((p ^ e : ℕ) : ℤ)
    have ha_eq : ∀ k : Fin K, a k = ((p ^ e : ℕ) : ℤ) * a' k := fun k ↦
      (Int.mul_ediv_cancel' (he_eq ▸ Nat.tupleGcd_dvd_coeff (p ^ h) a k)).symm
    have ha'_prim : ¬ ∀ k : Fin K, (p : ℤ) ∣ a' k := fun hall ↦ by
      have hdvd_next : p ^ (e + 1) ∣ p ^ e := he_eq ▸ Nat.dvd_tupleGcd_iff.mpr
        ⟨pow_dvd_pow p (by omega), fun k ↦ by
          rw [ha_eq k, pow_succ, Nat.cast_mul]; exact mul_dvd_mul_left _ (hall k)⟩
      exact absurd (Nat.le_of_dvd (pow_pos hp.pos e) hdvd_next)
        (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)))
    have hsplit : p ^ h = p ^ h' * p ^ e := by rw [← pow_add]; congr 1; omega
    have hfact : completePolyModSum K (p ^ h) a =
        ((p ^ e : ℕ) : ℂ) * completePolyModSum K (p ^ h') a' := by
      rw [completePolyModSum_eq_polySum, completePolyModSum_eq_polySum, polySum, hsplit]
      have hdiv : ∀ u : ℕ,
          ((((polyOfCoeff a).eval (u : ℤ) : ℤ) : ℝ) / ((p ^ h' * p ^ e : ℕ) : ℝ)) =
            (((polyOfCoeff a').eval (u : ℤ) : ℤ) : ℝ) / ((p ^ h' : ℕ) : ℝ) := fun u ↦ by
        have hev : (polyOfCoeff a).eval (u : ℤ) =
            ((p ^ e : ℕ) : ℤ) * (polyOfCoeff a').eval (u : ℤ) := by
          simp only [eval_polyOfCoeff, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [ha_eq k, mul_assoc]
        rw [hev]; push_cast
        rw [mul_comm ((p : ℝ) ^ h'),
          mul_div_mul_left _ _ (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero))]
      simp_rw [hdiv]
      exact sum_range_mul_stdExp_poly (pow_ne_zero h' hp.ne_zero) (polyOfCoeff a')
    rw [hfact, norm_mul, Complex.norm_natCast]
    have hbound := norm_completePolyModSum_prime_pow_le hK hp (by omega : 1 ≤ h') a' ha'_prim
    have hpow_alg : ((p ^ e : ℕ) : ℝ) * ((p ^ h' : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) =
        ((p ^ e : ℕ) : ℝ) ^ (1 / (K : ℝ)) * ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
      rw [show ((p ^ h : ℕ) : ℝ) = ((p ^ e : ℕ) : ℝ) * ((p ^ h' : ℕ) : ℝ) by
        rw [hsplit, mul_comm, Nat.cast_mul],
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc,
        ← Real.rpow_add (Nat.cast_pos.mpr (pow_pos hp.pos e)), add_sub_cancel, Real.rpow_one]
    calc ((p ^ e : ℕ) : ℝ) * ‖completePolyModSum K (p ^ h') a'‖
        ≤ ((p ^ e : ℕ) : ℝ) * (huaPrimePowConst K * ((p ^ h' : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
      _ = huaPrimePowConst K * ((p ^ e : ℕ) : ℝ) ^ (1 / (K : ℝ)) *
            ((p ^ h : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
          rw [mul_left_comm, hpow_alg, mul_assoc]

/-! ### 5. General moduli and Hua's complete polynomial exponential sum bound -/

/-- Prime-factor-explicit Hua bound for every positive modulus `q ≥ 1`:
$\|S(q; a)\| \le C_0(K)^{\omega(q)} \gcd(q, a)^{1/K} q^{1 - 1/K}$. -/
theorem norm_completePolyModSum_le_primeFactors_pow {K : ℕ} (hK : 2 ≤ K) :
    ∀ (q : ℕ) (a : Fin K → ℤ), 1 ≤ q →
      ‖completePolyModSum K q a‖ ≤
        (huaPrimePowConst K) ^ q.primeFactors.card *
          (Nat.tupleGcd q a : ℝ) ^ (1 / (K : ℝ)) * (q : ℝ) ^ (1 - 1 / (K : ℝ)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro a hq
    rcases eq_or_ne q 1 with rfl | hq1; · simp
    set p := q.minFac
    have hp : p.Prime := Nat.minFac_prime hq1
    set h := q.factorization p
    have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd q, by omega⟩))
    set q₁ := p ^ h
    have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
    set q₂ := q / q₁
    have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
    have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) (pow_pos hp.pos h)
    have hq₂_lt : q₂ < q := by
      calc q₂ = 1 * q₂ := (one_mul q₂).symm
        _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_right
            (one_lt_pow₀ hp.one_lt (by omega : h ≠ 0)) hq₂_pos
        _ = q := hq_eq.symm
    have hcop : Nat.Coprime q₁ q₂ := Nat.Coprime.pow_left h (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have hle := (hp.pow_dvd_iff_le_factorization (by omega : q ≠ 0)).mp
        (by rw [hq_eq, pow_succ]; exact Nat.mul_dvd_mul_left q₁ hd)
      omega)
    have hp_not_q₂ : p ∉ q₂.primeFactors := fun hmem ↦ by
      have hd : p ∣ q₁.gcd q₂ :=
        Nat.dvd_gcd (dvd_pow_self p (by omega : h ≠ 0)) (Nat.mem_primeFactors.mp hmem).2.1
      rw [hcop] at hd
      exact hp.not_dvd_one hd
    have hcard_eq : q.primeFactors.card = q₂.primeFactors.card + 1 := by
      rw [hq_eq, Nat.primeFactors_mul (pow_ne_zero h hp.ne_zero) (by omega),
        Nat.primeFactors_pow p (by omega : h ≠ 0), hp.primeFactors,
        show ({p} ∪ q₂.primeFactors) = insert p q₂.primeFactors by simp,
        Finset.card_insert_of_notMem hp_not_q₂]
    rw [hq_eq, completePolyModSum_mul_of_coprime K hcop a, norm_mul]
    set a₁ : Fin K → ℤ := fun k ↦ a k * (q₂ : ℤ) ^ k.val
    set a₂ : Fin K → ℤ := fun k ↦ a k * (q₁ : ℤ) ^ k.val
    have hb1 := norm_completePolyModSum_prime_pow_le_gcd hK hp h a₁
    have hb2 := ih q₂ hq₂_lt a₂ hq₂_pos
    rw [Nat.tupleGcd_mul_pow_of_coprime hcop a] at hb1
    rw [Nat.tupleGcd_mul_pow_of_coprime hcop.symm a] at hb2
    have hC_nn : 0 ≤ huaPrimePowConst K :=
      le_trans zero_le_one (one_le_huaPrimePowConst (by omega))
    calc ‖completePolyModSum K q₁ a₁‖ * ‖completePolyModSum K q₂ a₂‖
        ≤ (huaPrimePowConst K * (Nat.tupleGcd q₁ a : ℝ) ^ (1 / (K : ℝ)) *
            (q₁ : ℝ) ^ (1 - 1 / (K : ℝ))) *
          ((huaPrimePowConst K) ^ q₂.primeFactors.card *
            (Nat.tupleGcd q₂ a : ℝ) ^ (1 / (K : ℝ)) * (q₂ : ℝ) ^ (1 - 1 / (K : ℝ))) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = (huaPrimePowConst K) ^ (q₂.primeFactors.card + 1) *
            (((Nat.tupleGcd q₁ a : ℝ) * (Nat.tupleGcd q₂ a : ℝ)) ^ (1 / (K : ℝ))) *
            (((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 - 1 / (K : ℝ))) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), pow_succ']
          ring
      _ = (huaPrimePowConst K) ^ (q₁ * q₂).primeFactors.card *
            (Nat.tupleGcd (q₁ * q₂) a : ℝ) ^ (1 / (K : ℝ)) *
            ((q₁ * q₂ : ℕ) : ℝ) ^ (1 - 1 / (K : ℝ)) := by
          rw [← hq_eq, hcard_eq, hq_eq, Nat.tupleGcd_mul_of_coprime hcop a, Nat.cast_mul,
            Nat.cast_mul]

/-- Explicit constant $C(K, \varepsilon) = C_0(K)^{\lfloor C_0(K)^{1/\varepsilon} \rfloor_+ + 1}$
in Hua's complete polynomial exponential sum bound. -/
noncomputable def huaBoundConst (K : ℕ) (ε : ℝ) : ℝ :=
  (huaPrimePowConst K) ^ (⌊(huaPrimePowConst K) ^ (1 / ε)⌋₊ + 1)

/-- Definitional expansion of `CircleMethod.huaBoundConst`. -/
theorem huaBoundConst_def (K : ℕ) (ε : ℝ) :
    huaBoundConst K ε = (huaPrimePowConst K) ^ (⌊(huaPrimePowConst K) ^ (1 / ε)⌋₊ + 1) := rfl

/-- Positivity of `CircleMethod.huaBoundConst K ε` for every `K ≥ 1`. -/
theorem huaBoundConst_pos {K : ℕ} (hK : 1 ≤ K) (ε : ℝ) : 0 < huaBoundConst K ε := by
  rw [huaBoundConst_def]
  have : (0 : ℝ) < huaPrimePowConst K := lt_of_lt_of_le zero_lt_one (one_le_huaPrimePowConst hK)
  positivity

private lemma pow_card_primeFactors_le_rpow {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    {q : ℕ} (hq : 1 ≤ q) :
    A ^ q.primeFactors.card ≤ A ^ (⌊A ^ (1 / ε)⌋₊ + 1) * (q : ℝ) ^ ε := by
  set P : ℕ := ⌊A ^ (1 / ε)⌋₊ + 1
  have hterm : ∀ p ∈ q.primeFactors, A ≤ (if p < P then A else 1) * (p : ℝ) ^ ε := fun p hp ↦ by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    split_ifs with hlt
    · exact le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hp1 hε.le)
    · rw [one_mul]
      calc A = (A ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity)
            ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (by omega : P ≤ p))).le hε.le
  have hprod_const : (∏ p ∈ q.primeFactors, (if p < P then A else 1)) ≤ A ^ P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ by linarith) (fun _ _ _ ↦ hA)
  have hprod_p : (∏ p ∈ q.primeFactors, (p : ℝ) ^ ε) ≤ (q : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ Nat.cast_nonneg p), ← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)) hε.le
  calc A ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, A := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ q.primeFactors, (if p < P then A else 1) * (p : ℝ) ^ ε :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) hterm
    _ = (∏ p ∈ q.primeFactors, (if p < P then A else 1)) *
          ∏ p ∈ q.primeFactors, (p : ℝ) ^ ε := Finset.prod_mul_distrib
    _ ≤ A ^ P * (q : ℝ) ^ ε :=
        mul_le_mul hprod_const hprod_p (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- Explicit Hua bound for complete polynomial exponential sums modulo any `q ≥ 1`:
for every `K ≥ 2`, `ε > 0`, `q ≥ 1`, and `a : Fin K → ℤ`,
$\|S(q; a)\| \le C(K, \varepsilon)\, \gcd(q, a)^{1/K}\, q^{1 - 1/K + \varepsilon}$. -/
theorem norm_completePolyModSum_le_huaBoundConst {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (q : ℕ) (a : Fin K → ℤ) (hq : 1 ≤ q) :
    ‖completePolyModSum K q a‖ ≤
      huaBoundConst K ε * (Nat.tupleGcd q a : ℝ) ^ (1 / (K : ℝ)) *
        (q : ℝ) ^ (1 - 1 / (K : ℝ) + ε) := by
  have h1 := norm_completePolyModSum_le_primeFactors_pow hK q a hq
  have h2 := pow_card_primeFactors_le_rpow (one_le_huaPrimePowConst (by omega : 1 ≤ K)) hε hq
  rw [huaBoundConst_def]
  calc ‖completePolyModSum K q a‖
      ≤ (huaPrimePowConst K) ^ q.primeFactors.card *
          (Nat.tupleGcd q a : ℝ) ^ (1 / (K : ℝ)) * (q : ℝ) ^ (1 - 1 / (K : ℝ)) := h1
    _ ≤ ((huaPrimePowConst K) ^ (⌊(huaPrimePowConst K) ^ (1 / ε)⌋₊ + 1) * (q : ℝ) ^ ε) *
          (Nat.tupleGcd q a : ℝ) ^ (1 / (K : ℝ)) * (q : ℝ) ^ (1 - 1 / (K : ℝ)) := by gcongr
    _ = (huaPrimePowConst K) ^ (⌊(huaPrimePowConst K) ^ (1 / ε)⌋₊ + 1) *
          (Nat.tupleGcd q a : ℝ) ^ (1 / (K : ℝ)) *
          ((q : ℝ) ^ (1 - 1 / (K : ℝ)) * (q : ℝ) ^ ε) := by ring
    _ = (huaPrimePowConst K) ^ (⌊(huaPrimePowConst K) ^ (1 / ε)⌋₊ + 1) *
          (Nat.tupleGcd q a : ℝ) ^ (1 / (K : ℝ)) * (q : ℝ) ^ (1 - 1 / (K : ℝ) + ε) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hq)]

/-- Hua's complete polynomial exponential sum bound: for every degree `K ≥ 2` and every `ε > 0`,
there exists `C > 0` such that for all moduli `q ≥ 1` and coefficient tuples `a : Fin K → ℤ`,
$\|S(q; a)\| \le C\, \gcd(q, a)^{1/K}\, q^{1 - 1/K + \varepsilon}$. -/
theorem exists_hua_completePolyModSum_bound {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) (a : Fin K → ℤ), 1 ≤ q →
      ‖completePolyModSum K q a‖ ≤
        C * (Nat.tupleGcd q a : ℝ) ^ (1 / (K : ℝ)) * (q : ℝ) ^ (1 - 1 / (K : ℝ) + ε) :=
  ⟨huaBoundConst K ε, huaBoundConst_pos (by omega) ε,
    fun q a hq ↦ norm_completePolyModSum_le_huaBoundConst hK hε q a hq⟩

/-- Concrete evaluation of `CircleMethod.completePolyModSum` at `K = 2`, `q = 4`, and `a = ![0, 1]`
(quadratic Gauss sum $\sum_{u = 0}^{3} e(u^2 / 4) = 2 + 2i$). -/
theorem completePolyModSum_two_four_witness :
    completePolyModSum 2 4 (![0, 1] : Fin 2 → ℤ) = 2 + 2 * Complex.I := by
  have hquarter : stdExp (1 / 4 : ℝ) = Complex.I := by
    rw [stdExp_def,
      show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  rw [completePolyModSum_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    pow_one, Int.cast_zero, Int.cast_one, zero_mul, one_mul, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  rw [show (0 : ℝ) ^ (1 + 1) / 4 = 0 by norm_num,
    show (1 : ℝ) ^ (1 + 1) / 4 = 1 / 4 by norm_num,
    show (2 : ℝ) ^ (1 + 1) / 4 = ((1 : ℤ) : ℝ) by norm_num,
    show (3 : ℝ) ^ (1 + 1) / 4 = 1 / 4 + ((2 : ℤ) : ℝ) by norm_num,
    stdExp_zero, stdExp_intCast, stdExp_add_intCast, hquarter]
  ring

end CircleMethod

namespace Nat

/-- Concrete evaluation of `Nat.tupleGcd` on the primitive quadratic tuple `![0, 1]` mod `4`. -/
theorem tupleGcd_four_quadratic_witness :
    tupleGcd 4 (![0, 1] : Fin 2 → ℤ) = 1 := by
  refine Nat.dvd_one.mp ?_
  have h1 := tupleGcd_dvd_coeff 4 (![0, 1] : Fin 2 → ℤ) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  exact_mod_cast h1

/-- Concrete evaluation of `Nat.tupleGcd` on the non-primitive tuple `![2, 2]` mod `4`. -/
theorem tupleGcd_four_even_witness :
    tupleGcd 4 (![2, 2] : Fin 2 → ℤ) = 2 := by
  refine Nat.dvd_antisymm ?_
    (dvd_tupleGcd_iff.mpr ⟨by decide, fun k ↦ by fin_cases k <;> decide⟩)
  have h0 := tupleGcd_dvd_coeff 4 (![2, 2] : Fin 2 → ℤ) 0
  simp only [Matrix.cons_val_zero] at h0
  exact_mod_cast h0

end Nat
