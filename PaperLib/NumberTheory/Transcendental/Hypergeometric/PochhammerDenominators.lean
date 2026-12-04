/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Transcendental.LcmUptoBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.LcmUpto

/-!
# Pochhammer Identities, Beukers' Denominator Lemma, and Ratio Denominator Bounds

This module develops algebraic identities and unconditional arithmetic denominator estimates for
ascending Pochhammer ratios under standard Lean axioms:

1. **Alternating binomial–Pochhammer identity
   (`PaperLib.Pochhammer.sum_choose_neg_one_pow_mul_ascPochhammer_div`)**: proves the finite
   identity
   $$\sum_{v=0}^M \binom{M}{v} (-1)^{M - v} \frac{(a)_v}{(b)_v} =
     (-1)^M \frac{(b - a)_M}{(b)_M}$$
   over any field `K` whenever $b + j \neq 0$ for all $0 \le j < M$.
2. **Beukers' denominators (`PaperLib.Pochhammer.nuRat`, `PaperLib.Pochhammer.muNat`,
   `PaperLib.Pochhammer.muRat`) and Beukers' Lemma
   (`PaperLib.Pochhammer.beukers_ascPochhammer_div_factorial_int`)**: defines
   $\nu(u) = u \prod_{q \mid u} q^{1/(q - 1)}$,
   $\mu_n(a) = \mathrm{den}(a)^n \prod_{q \mid \mathrm{den}(a)} q^{\lfloor n / (q - 1) \rfloor}$,
   and $\mu(a) = \mathrm{den}(a) \prod_{q \mid \mathrm{den}(a)} q^{1/(q - 1)}$, establishes
   divisibility and logarithmic bounds (`PaperLib.Pochhammer.muNat_dvd_of_le`,
   `PaperLib.Pochhammer.muNat_mul_dvd`, `PaperLib.Pochhammer.log_muNat_le`), proves prime-power
   counting bounds in arithmetic progressions
   (`PaperLib.Pochhammer.card_filter_dvd_int_add_mul_ge`,
   `PaperLib.Pochhammer.card_filter_dvd_int_add_mul_le`), and proves that
   $\mu_n(a) (a)_k / k! \in \mathbb{Z}$ for all $k \le n$.
3. **Common denominators of Pochhammer ratios (`PaperLib.Pochhammer.ratSetDen`,
   `PaperLib.Pochhammer.factorial_div_ascPochhammer_mul_lcmUpto_int`,
   `PaperLib.Pochhammer.pochhammerRatioDen`, `PaperLib.Pochhammer.log_pochhammerRatioDen_le`)**:
   establishes integrality of
   $\mathrm{lcm}(1, \dots, |\mathrm{num}(b)| + n\,\mathrm{den}(b)) \cdot k! / (b)_k$, the
   divisibility $D_n(a, b) \mid \mu_n(a) \mathrm{lcm}(1, \dots, |\mathrm{num}(b)| +
   n\,\mathrm{den}(b))$, and the unconditional exponential bound
   $$\log D_n(a, b) \le n \log \mu(a) + \log 4 \cdot (|\mathrm{num}(b)| + n\,\mathrm{den}(b)).$$

## Main declarations

* `PaperLib.Pochhammer.sum_choose_neg_one_pow_mul_ascPochhammer_div`
* `PaperLib.Pochhammer.nuRat`, `PaperLib.Pochhammer.muNat`, `PaperLib.Pochhammer.muRat`,
  `PaperLib.Pochhammer.log_muNat_le`
* `PaperLib.Pochhammer.card_filter_dvd_int_add_mul_ge`,
  `PaperLib.Pochhammer.card_filter_dvd_int_add_mul_le`
* `PaperLib.Pochhammer.beukers_ascPochhammer_div_factorial_int`,
  `PaperLib.Pochhammer.beukers_ascPochhammer_div_factorial_den_eq_one`,
  `PaperLib.Pochhammer.muNat_mul_genBinom_int`
* `PaperLib.Pochhammer.ratSetDen`,
  `PaperLib.Pochhammer.factorial_div_ascPochhammer_mul_lcmUpto_int`
* `PaperLib.Pochhammer.pochhammerRatioDen`,
  `PaperLib.Pochhammer.pochhammerRatioDen_dvd_muNat_mul_lcmUpto`,
  `PaperLib.Pochhammer.log_pochhammerRatioDen_le`
-/

public section

namespace PaperLib.Pochhammer

/-! ### 1. Algebraic Binomial–Pochhammer Identity -/

section AlgebraicIdentities

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {b : K} {M : ℕ}
    (hb : ∀ j < M, b + (j : K) ≠ 0) : (ascPochhammer K M).eval b ≠ 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero (ih fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)) (hb M (Nat.lt_succ_self M))

private lemma sum_choose_neg_one_pow_mul_ascPochhammer_div_aux {K : Type*} [Field K] :
    ∀ (M : ℕ) (a b : K), (∀ j < M, b + (j : K) ≠ 0) →
      ∑ v ∈ Finset.range (M + 1),
        (Nat.choose M v : K) * (-1 : K) ^ (M - v) *
          ((ascPochhammer K v).eval a / (ascPochhammer K v).eval b) =
        (-1 : K) ^ M * ((ascPochhammer K M).eval (b - a) / (ascPochhammer K M).eval b)
  | 0, a, b, _ => by simp
  | M + 1, a, b, hb => by
    have hb0 : b ≠ 0 := by simpa using hb 0 (Nat.zero_lt_succ M)
    have hb_le : ∀ j < M, b + (j : K) ≠ 0 := fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)
    have hb_succ : ∀ j < M, (b + 1) + (j : K) ≠ 0 := fun j hj ↦ by
      have h1 : (b + 1) + (j : K) = b + ((j + 1 : ℕ) : K) := by push_cast; ring
      rw [h1]
      exact hb (j + 1) (Nat.succ_lt_succ hj)
    have hP_b : (ascPochhammer K M).eval b ≠ 0 := ascPochhammer_eval_ne_zero hb_le
    have hP_b1 : (ascPochhammer K M).eval (b + 1) ≠ 0 := ascPochhammer_eval_ne_zero hb_succ
    have hP_b_succ : (ascPochhammer K (M + 1)).eval b ≠ 0 := ascPochhammer_eval_ne_zero hb
    let F : ℕ → K := fun v ↦ (ascPochhammer K v).eval a / (ascPochhammer K v).eval b
    have hsplit :
        ∑ v ∈ Finset.range (M + 2),
          (Nat.choose (M + 1) v : K) * (-1 : K) ^ (M + 1 - v) * F v =
        -(∑ v ∈ Finset.range (M + 1), (Nat.choose M v : K) * (-1 : K) ^ (M - v) * F v) +
          ∑ v ∈ Finset.range (M + 1),
            (Nat.choose M v : K) * (-1 : K) ^ (M - v) * F (v + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        one_mul, one_mul]
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
      rw [Finset.sum_range_succ' (fun v ↦ (Nat.choose M v : K) * (-1 : K) ^ (M - v) * F v),
        Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
      rw [Finset.sum_range_succ (fun v ↦ (Nat.choose M v : K) * (-1 : K) ^ (M - v) * F (v + 1)),
        Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul]
      have hmid :
          ∑ x ∈ Finset.range M,
            (Nat.choose (M + 1) (x + 1) : K) * (-1 : K) ^ (M + 1 - (x + 1)) * F (x + 1) =
          -(∑ x ∈ Finset.range M,
              (Nat.choose M (x + 1) : K) * (-1 : K) ^ (M - (x + 1)) * F (x + 1)) +
            ∑ x ∈ Finset.range M,
              (Nat.choose M x : K) * (-1 : K) ^ (M - x) * F (x + 1) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxM : x + 1 ≤ M := Finset.mem_range.mp hx
        rw [Nat.choose_succ_succ M x, Nat.cast_add, show M + 1 - (x + 1) = M - x by omega]
        have hpow : (-1 : K) ^ (M - x) = -((-1 : K) ^ (M - (x + 1))) := by
          have hsub : M - x = (M - (x + 1)) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hpow]
        ring
      rw [hmid]
      have hpow0 : (-1 : K) ^ (M + 1) = -((-1 : K) ^ M) := by rw [pow_succ]; ring
      rw [hpow0]
      ring
    have hF_succ : ∀ v : ℕ,
        F (v + 1) = (a / b) * ((ascPochhammer K v).eval (a + 1) /
          (ascPochhammer K v).eval (b + 1)) := fun v ↦ by
      simp only [F, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
      ring
    have hsum1 :
        ∑ v ∈ Finset.range (M + 1), (Nat.choose M v : K) * (-1 : K) ^ (M - v) * F v =
          (-1 : K) ^ M * ((ascPochhammer K M).eval (b - a) / (ascPochhammer K M).eval b) :=
      sum_choose_neg_one_pow_mul_ascPochhammer_div_aux M a b hb_le
    have hsum2 :
        ∑ v ∈ Finset.range (M + 1), (Nat.choose M v : K) * (-1 : K) ^ (M - v) * F (v + 1) =
          (a / b) * ((-1 : K) ^ M *
            ((ascPochhammer K M).eval (b - a) / (ascPochhammer K M).eval (b + 1))) := by
      have hrew :
          ∑ v ∈ Finset.range (M + 1), (Nat.choose M v : K) * (-1 : K) ^ (M - v) * F (v + 1) =
            (a / b) * ∑ v ∈ Finset.range (M + 1),
              (Nat.choose M v : K) * (-1 : K) ^ (M - v) *
                ((ascPochhammer K v).eval (a + 1) / (ascPochhammer K v).eval (b + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hF_succ v]; ring
      rw [hrew, sum_choose_neg_one_pow_mul_ascPochhammer_div_aux M (a + 1) (b + 1) hb_succ,
        show (b + 1) - (a + 1) = b - a by ring]
    change ∑ v ∈ Finset.range (M + 2),
      (Nat.choose (M + 1) v : K) * (-1 : K) ^ (M + 1 - v) * F v =
      (-1 : K) ^ (M + 1) * ((ascPochhammer K (M + 1)).eval (b - a) /
        (ascPochhammer K (M + 1)).eval b)
    rw [hsplit, hsum1, hsum2]
    have h1 : (ascPochhammer K (M + 1)).eval (b - a) =
        (ascPochhammer K M).eval (b - a) * (b - a + (M : K)) := by
      rw [ascPochhammer_succ_eval]
    have h2 : (ascPochhammer K (M + 1)).eval b =
        (ascPochhammer K M).eval b * (b + (M : K)) := by
      rw [ascPochhammer_succ_eval]
    have h_rel : b * (ascPochhammer K M).eval (b + 1) =
        (ascPochhammer K M).eval b * (b + (M : K)) := by
      rw [← h2, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [h1, h2]
    have h_inv : ((ascPochhammer K M).eval (b + 1))⁻¹ =
        b / ((ascPochhammer K M).eval b * (b + (M : K))) := by
      have hbm : b + (M : K) ≠ 0 := hb M (Nat.lt_succ_self M)
      rw [← h_rel]
      field_simp
    rw [div_eq_mul_inv ((ascPochhammer K M).eval (b - a)) ((ascPochhammer K M).eval (b + 1)), h_inv,
      pow_succ]
    have hbm : b + (M : K) ≠ 0 := hb M (Nat.lt_succ_self M)
    field_simp
    ring

/-- **Binomial–Pochhammer identity**: over any field `K`,
$$\sum_{v=0}^M \binom{M}{v} (-1)^{M - v} \frac{(a)_v}{(b)_v} =
  (-1)^M \frac{(b - a)_M}{(b)_M}$$
whenever $b + j \neq 0$ for all $0 \le j < M$. -/
theorem sum_choose_neg_one_pow_mul_ascPochhammer_div
    {K : Type*} [Field K] (a b : K) (M : ℕ)
    (hb : ∀ j < M, b + (j : K) ≠ 0) :
    ∑ v ∈ Finset.range (M + 1),
      (Nat.choose M v : K) * (-1 : K) ^ (M - v) *
        ((ascPochhammer K v).eval a / (ascPochhammer K v).eval b) =
      (-1 : K) ^ M * ((ascPochhammer K M).eval (b - a) / (ascPochhammer K M).eval b) :=
  sum_choose_neg_one_pow_mul_ascPochhammer_div_aux M a b hb

end AlgebraicIdentities

/-! ### 2. Arithmetic Denominators `nuRat`, `muNat`, and `muRat` -/

section DenominatorDefs

/-- Real constant $\nu(u) = u \prod_{q \mid u} q^{1/(q - 1)}$ for $u \in \mathbb{N}$. -/
noncomputable def nuRat (u : ℕ) : ℝ :=
  u * ∏ q ∈ u.primeFactors, (q : ℝ) ^ ((1 : ℝ) / (q - 1))

theorem nuRat_def (u : ℕ) :
    nuRat u = u * ∏ q ∈ u.primeFactors, (q : ℝ) ^ ((1 : ℝ) / (q - 1)) := by rfl

theorem nuRat_pos {u : ℕ} (hu : 0 < u) : 0 < nuRat u := by
  rw [nuRat_def]
  refine mul_pos (Nat.cast_pos.mpr hu) (Finset.prod_pos fun q hq ↦ ?_)
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos) _

theorem nuRat_ne_zero {u : ℕ} (hu : 0 < u) : nuRat u ≠ 0 :=
  (nuRat_pos hu).ne'

theorem one_le_nuRat {u : ℕ} (hu : 1 ≤ u) : 1 ≤ nuRat u := by
  rw [nuRat_def]
  have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu
  have hprod : 1 ≤ ∏ q ∈ u.primeFactors, (q : ℝ) ^ ((1 : ℝ) / (q - 1)) := by
    refine Finset.one_le_prod₀ fun q hq ↦ Real.one_le_rpow ?_ ?_
    · exact Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hq).one_le
    · have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hq).two_le
      have hsub : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
      positivity
  exact one_le_mul_of_one_le_of_one_le hu1 hprod

theorem log_nuRat_nonneg {u : ℕ} (hu : 1 ≤ u) : 0 ≤ Real.log (nuRat u) :=
  Real.log_nonneg (one_le_nuRat hu)

theorem nuRat_two : nuRat 2 = 4 := by
  rw [nuRat_def, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton]
  norm_num

/-- Beukers' integer denominator
$$\mu_n(a) = \mathrm{den}(a)^n \prod_{\substack{q \text{ prime} \\ q \mid \mathrm{den}(a)}}
  q^{\lfloor n / (q - 1) \rfloor}.$$ -/
def muNat (n : ℕ) (a : ℚ) : ℕ :=
  a.den ^ n * ∏ q ∈ a.den.primeFactors, q ^ (n / (q - 1))

theorem muNat_def (n : ℕ) (a : ℚ) :
    muNat n a = a.den ^ n * ∏ q ∈ a.den.primeFactors, q ^ (n / (q - 1)) := by rfl

theorem muNat_pos (n : ℕ) (a : ℚ) : 0 < muNat n a := by
  rw [muNat_def]
  refine mul_pos (pow_pos a.pos n) (Finset.prod_pos fun q hq ↦ ?_)
  exact pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

theorem muNat_ne_zero (n : ℕ) (a : ℚ) : muNat n a ≠ 0 :=
  (muNat_pos n a).ne'

theorem one_le_muNat (n : ℕ) (a : ℚ) : 1 ≤ muNat n a :=
  muNat_pos n a

@[simp, grind =]
theorem muNat_zero_left (a : ℚ) : muNat 0 a = 1 := by
  simp [muNat_def]

@[simp, grind =]
theorem muNat_one_eq (n : ℕ) : muNat n 1 = 1 := by
  simp [muNat_def]

@[simp, grind =]
theorem muNat_add_int (n : ℕ) (a : ℚ) (k : ℤ) : muNat n (a + k) = muNat n a := by
  simp [muNat_def, Rat.add_intCast_den]

@[simp, grind =]
theorem muNat_sub_int (n : ℕ) (a : ℚ) (k : ℤ) : muNat n (a - k) = muNat n a := by
  rw [sub_eq_add_neg, ← Int.cast_neg, muNat_add_int]

@[simp, grind =]
theorem muNat_neg (n : ℕ) (a : ℚ) : muNat n (-a) = muNat n a := by
  simp [muNat_def]

theorem muNat_dvd_of_den_dvd {n : ℕ} {a b : ℚ} (h : a.den ∣ b.den) :
    muNat n a ∣ muNat n b := by
  rw [muNat_def, muNat_def]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd h n) ?_
  have hsub : a.den.primeFactors ⊆ b.den.primeFactors :=
    Nat.primeFactors_mono h b.den_nz
  exact Finset.prod_dvd_prod_of_subset _ _ (fun q ↦ q ^ (n / (q - 1))) hsub

theorem muNat_dvd_of_le {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (a : ℚ) :
    muNat n₁ a ∣ muNat n₂ a := by
  rw [muNat_def, muNat_def]
  refine mul_dvd_mul (pow_dvd_pow a.den h) ?_
  exact Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦ pow_dvd_pow q (Nat.div_le_div_right h)

private lemma nat_div_add_div_le (n₁ n₂ d : ℕ) : n₁ / d + n₂ / d ≤ (n₁ + n₂) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd), add_mul]
  exact add_le_add (Nat.div_mul_le_self n₁ d) (Nat.div_mul_le_self n₂ d)

theorem muNat_mul_dvd (n₁ n₂ : ℕ) (a : ℚ) :
    muNat n₁ a * muNat n₂ a ∣ muNat (n₁ + n₂) a := by
  rw [muNat_def, muNat_def, muNat_def]
  have hpow : a.den ^ n₁ * a.den ^ n₂ = a.den ^ (n₁ + n₂) := (pow_add a.den n₁ n₂).symm
  have hprod :
      (∏ q ∈ a.den.primeFactors, q ^ (n₁ / (q - 1))) *
        (∏ q ∈ a.den.primeFactors, q ^ (n₂ / (q - 1))) ∣
        ∏ q ∈ a.den.primeFactors, q ^ ((n₁ + n₂) / (q - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦ ?_
    rw [← pow_add]
    exact pow_dvd_pow q (nat_div_add_div_le n₁ n₂ (q - 1))
  calc
    (a.den ^ n₁ * ∏ q ∈ a.den.primeFactors, q ^ (n₁ / (q - 1))) *
        (a.den ^ n₂ * ∏ q ∈ a.den.primeFactors, q ^ (n₂ / (q - 1)))
      = (a.den ^ n₁ * a.den ^ n₂) *
          ((∏ q ∈ a.den.primeFactors, q ^ (n₁ / (q - 1))) *
            (∏ q ∈ a.den.primeFactors, q ^ (n₂ / (q - 1)))) := by ring
    _ ∣ a.den ^ (n₁ + n₂) * ∏ q ∈ a.den.primeFactors, q ^ ((n₁ + n₂) / (q - 1)) :=
      mul_dvd_mul hpow.dvd hprod

/-- Real constant $\mu(a) = \mathrm{den}(a) \prod_{q \mid \mathrm{den}(a)} q^{1/(q - 1)}$
for $a \in \mathbb{Q}$. -/
noncomputable def muRat (a : ℚ) : ℝ :=
  a.den * ∏ q ∈ a.den.primeFactors, (q : ℝ) ^ ((1 : ℝ) / (q - 1))

theorem muRat_def (a : ℚ) :
    muRat a = a.den * ∏ q ∈ a.den.primeFactors, (q : ℝ) ^ ((1 : ℝ) / (q - 1)) := by rfl

theorem muRat_pos (a : ℚ) : 0 < muRat a := by
  rw [muRat_def]
  refine mul_pos (Nat.cast_pos.mpr a.pos) (Finset.prod_pos fun q hq ↦ ?_)
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos) _

theorem muRat_ne_zero (a : ℚ) : muRat a ≠ 0 :=
  (muRat_pos a).ne'

theorem one_le_muRat (a : ℚ) : 1 ≤ muRat a := by
  rw [muRat_def]
  have hden : (1 : ℝ) ≤ a.den := Nat.one_le_cast.mpr a.pos
  have hprod : 1 ≤ ∏ q ∈ a.den.primeFactors, (q : ℝ) ^ ((1 : ℝ) / (q - 1)) := by
    refine Finset.one_le_prod₀ fun q hq ↦ Real.one_le_rpow ?_ ?_
    · exact Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hq).one_le
    · have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hq).two_le
      have hsub : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
      positivity
  exact one_le_mul_of_one_le_of_one_le hden hprod

@[simp, grind =]
theorem muRat_one : muRat 1 = 1 := by
  simp [muRat_def]

theorem muRat_inv_nat {u : ℕ} (hu : 1 ≤ u) : muRat (1 / (u : ℚ)) = nuRat u := by
  have hden : (1 / (u : ℚ)).den = u := by
    rw [one_div, Rat.inv_natCast_den_of_pos (by omega)]
  rw [muRat_def, nuRat_def, hden]

theorem log_muNat_le (n : ℕ) (a : ℚ) :
    Real.log (muNat n a) ≤ n * Real.log (muRat a) := by
  have hle : (muNat n a : ℝ) ≤ (muRat a) ^ n := by
    rw [muNat_def, muRat_def, mul_pow]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq_prime.one_le
    have hq_pos : (0 : ℝ) < q := by linarith
    rw [← Real.rpow_natCast (q : ℝ) (n / (q - 1)), ← Real.rpow_natCast ((q : ℝ) ^ _) n,
      ← Real.rpow_mul hq_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    rw [one_div_mul_eq_div]
    have hcast : ((n / (q - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((q - 1 : ℕ) : ℝ) :=
      Nat.cast_div_le
    rwa [Nat.cast_sub hq_prime.one_le, Nat.cast_one] at hcast
  calc
    Real.log (muNat n a) ≤ Real.log ((muRat a) ^ n) :=
      Real.log_le_log (Nat.cast_pos.mpr (muNat_pos n a)) hle
    _ = n * Real.log (muRat a) := Real.log_pow (muRat a) n

end DenominatorDefs

/-! ### 3. Arithmetic-Progression Prime-Power Counting and Beukers' Lemma -/

section ArithmeticProgressionCounting

/-- Lower bound for prime-power divisibility along an arithmetic progression: if `d` is coprime to
`q`, then at least `k / q ^ s` indices `j < k` satisfy `q ^ s ∣ (num + j * d).natAbs`. -/
theorem card_filter_dvd_int_add_mul_ge
    (num : ℤ) {d q : ℕ} (hq : q.Prime) (hcop : ¬ q ∣ d) (k s : ℕ) :
    k / q ^ s ≤ ((Finset.range k).filter
      fun j : ℕ ↦ q ^ s ∣ (num + (j : ℤ) * d).natAbs).card := by
  have hqs_pos : 0 < q ^ s := pow_pos hq.pos s
  have : NeZero (q ^ s) := ⟨hqs_pos.ne'⟩
  have hcop_qs : Nat.Coprime d (q ^ s) := (hq.coprime_iff_not_dvd.mpr hcop).symm.pow_right s
  let u : (ZMod (q ^ s))ˣ := ZMod.unitOfCoprime d hcop_qs
  let r : ℕ := (-(num : ZMod (q ^ s)) * (u⁻¹ : (ZMod (q ^ s))ˣ)).val
  have hr_lt : r < q ^ s := ZMod.val_lt _
  let f : ℕ → ℕ := fun b ↦ b * q ^ s + r
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hb
    have h1 := congrArg (· / q ^ s) hb
    dsimp only [f] at h1
    rw [add_comm (b₁ * q ^ s) r, add_comm (b₂ * q ^ s) r,
      Nat.add_mul_div_right _ _ hqs_pos, Nat.add_mul_div_right _ _ hqs_pos,
      Nat.div_eq_of_lt hr_lt] at h1
    omega
  have hf_mem : ∀ b ∈ Finset.range (k / q ^ s),
      f b ∈ (Finset.range k).filter fun j : ℕ ↦ q ^ s ∣ (num + (j : ℤ) * d).natAbs := by
    intro b hb
    rw [Finset.mem_range] at hb
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · calc
        b * q ^ s + r < (b + 1) * q ^ s := by rw [add_mul, one_mul]; omega
        _ ≤ (k / q ^ s) * q ^ s := Nat.mul_le_mul_right (q ^ s) hb
        _ ≤ k := Nat.div_mul_le_self k (q ^ s)
    · rw [← Int.natCast_dvd]
      have hzmod : ((num + ((f b : ℕ) : ℤ) * d : ℤ) : ZMod (q ^ s)) = 0 := by
        have hqs_zero : ((q ^ s : ℕ) : ZMod (q ^ s)) = 0 := ZMod.natCast_self (q ^ s)
        have h1 : ((r : ℕ) : ZMod (q ^ s)) = -(num : ZMod (q ^ s)) * (u⁻¹ : (ZMod (q ^ s))ˣ) :=
          ZMod.natCast_zmod_val _
        have h2 : ((d : ℕ) : ZMod (q ^ s)) = (u : (ZMod (q ^ s))ˣ) :=
          ZMod.coe_unitOfCoprime d hcop_qs
        dsimp only [f]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
          hqs_zero, mul_zero, zero_add, h1, h2]
        calc
          (num : ZMod (q ^ s)) + -(num : ZMod (q ^ s)) * ↑u⁻¹ * ↑u
            = (num : ZMod (q ^ s)) + -(num : ZMod (q ^ s)) * ((↑u⁻¹ : ZMod (q ^ s)) * ↑u) := by
                ring
          _ = (num : ZMod (q ^ s)) + -(num : ZMod (q ^ s)) * 1 := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = 0 := by ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ s)).mp hzmod
  calc
    k / q ^ s = (Finset.range (k / q ^ s)).card := (Finset.card_range _).symm
    _ = ((Finset.range (k / q ^ s)).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((Finset.range k).filter fun j : ℕ ↦ q ^ s ∣ (num + (j : ℤ) * d).natAbs).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)

/-- Upper bound for prime-power divisibility along an arithmetic progression: if `d` is coprime to
`q`, then at most `k / q ^ s + 1` indices `j < k` satisfy `q ^ s ∣ (num + j * d).natAbs`. -/
theorem card_filter_dvd_int_add_mul_le
    (num : ℤ) {d q : ℕ} (hq : q.Prime) (hcop : ¬ q ∣ d) (k s : ℕ) :
    ((Finset.range k).filter fun j : ℕ ↦ q ^ s ∣ (num + (j : ℤ) * d).natAbs).card ≤
      k / q ^ s + 1 := by
  have hqs_pos : 0 < q ^ s := pow_pos hq.pos s
  have hcop_qs : Nat.Coprime (q ^ s) d := (hq.coprime_iff_not_dvd.mpr hcop).pow_left s
  let S : Finset ℕ := (Finset.range k).filter fun j : ℕ ↦ q ^ s ∣ (num + (j : ℤ) * d).natAbs
  have hinj : Set.InjOn (fun j : ℕ ↦ j / q ^ s) (S : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    have hdvd1 : ((q ^ s : ℕ) : ℤ) ∣ num + (j₁ : ℤ) * d := Int.natCast_dvd.mpr hj₁.2
    have hdvd2 : ((q ^ s : ℕ) : ℤ) ∣ num + (j₂ : ℤ) * d := Int.natCast_dvd.mpr hj₂.2
    have hdiff : ((q ^ s : ℕ) : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * d := by
      have hsub := dvd_sub hdvd1 hdvd2
      have heq : (num + (j₁ : ℤ) * d) - (num + (j₂ : ℤ) * d) = ((j₁ : ℤ) - (j₂ : ℤ)) * d := by
        ring
      rwa [heq] at hsub
    have hmod1 : j₁ = (j₁ / q ^ s) * q ^ s + j₁ % q ^ s := by
      rw [mul_comm, Nat.div_add_mod]
    have hmod2 : j₂ = (j₂ / q ^ s) * q ^ s + j₂ % q ^ s := by
      rw [mul_comm, Nat.div_add_mod]
    have hdiv' : j₁ / q ^ s = j₂ / q ^ s := hdiv
    rw [hdiv'] at hmod1
    have hsub_mod : (j₁ : ℤ) - (j₂ : ℤ) = ((j₁ % q ^ s : ℕ) : ℤ) - ((j₂ % q ^ s : ℕ) : ℤ) := by
      omega
    rw [hsub_mod] at hdiff
    have hnat_dvd : q ^ s ∣ (((j₁ % q ^ s : ℕ) : ℤ) - ((j₂ % q ^ s : ℕ) : ℤ)).natAbs * d := by
      rw [← Int.natAbs_natCast d, ← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hdiff
    have hnat_dvd' : q ^ s ∣ (((j₁ % q ^ s : ℕ) : ℤ) - ((j₂ % q ^ s : ℕ) : ℤ)).natAbs :=
      hcop_qs.dvd_of_dvd_mul_right hnat_dvd
    have hlt1 : j₁ % q ^ s < q ^ s := Nat.mod_lt j₁ hqs_pos
    have hlt2 : j₂ % q ^ s < q ^ s := Nat.mod_lt j₂ hqs_pos
    have habs_lt : (((j₁ % q ^ s : ℕ) : ℤ) - ((j₂ % q ^ s : ℕ) : ℤ)).natAbs < q ^ s := by
      rcases le_total (j₁ % q ^ s) (j₂ % q ^ s) with hle | hle
      · rw [show ((j₁ % q ^ s : ℕ) : ℤ) - ((j₂ % q ^ s : ℕ) : ℤ) =
          -((j₂ % q ^ s - j₁ % q ^ s : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
        exact (Nat.sub_le _ _).trans_lt hlt2
      · rw [show ((j₁ % q ^ s : ℕ) : ℤ) - ((j₂ % q ^ s : ℕ) : ℤ) =
          ((j₁ % q ^ s - j₂ % q ^ s : ℕ) : ℤ) by omega, Int.natAbs_natCast]
        exact (Nat.sub_le _ _).trans_lt hlt1
    have habs_zero : (((j₁ % q ^ s : ℕ) : ℤ) - ((j₂ % q ^ s : ℕ) : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hnat_dvd' habs_lt
    have hmod_eq : j₁ % q ^ s = j₂ % q ^ s := by omega
    omega
  have himg : ∀ j ∈ S, j / q ^ s ∈ Finset.range (k / q ^ s + 1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right hj.1.le
  calc
    S.card = (S.image (fun j : ℕ ↦ j / q ^ s)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (k / q ^ s + 1)).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr himg)
    _ = k / q ^ s + 1 := Finset.card_range _

private lemma ascPochhammer_eval_rat_eq (a : ℚ) (k : ℕ) :
    (ascPochhammer ℚ k).eval a =
      ((∏ j ∈ Finset.range k, (a.num + (j : ℤ) * a.den) : ℤ) : ℚ) /
        ((a.den ^ k : ℕ) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ, pow_succ]
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hden0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    conv_lhs => rhs; rw [ha]
    push_cast
    have hprod_comm :
        (∏ x ∈ Finset.range k, ((a.num : ℚ) + (x : ℚ) * (a.den : ℚ))) =
          ∏ x ∈ Finset.range k, ((a.num : ℚ) + (a.den : ℚ) * (x : ℚ)) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hprod_comm]
    field_simp

/-- **Beukers' Lemma**: for any rational number $a \in \mathbb{Q}$ and integers $0 \le k \le n$,
the product $\mu_n(a) \frac{(a)_k}{k!}$ is an integer. -/
theorem beukers_ascPochhammer_div_factorial_int (a : ℚ) {k n : ℕ} (hkn : k ≤ n) :
    ∃ m : ℤ, (muNat n a : ℚ) * ((ascPochhammer ℚ k).eval a / (k.factorial : ℚ)) = m := by
  let P : ℤ := ∏ j ∈ Finset.range k, (a.num + (j : ℤ) * a.den)
  have hval :
      (muNat n a : ℚ) * ((ascPochhammer ℚ k).eval a / (k.factorial : ℚ)) =
        ((muNat n a : ℤ) * P : ℤ) / ((a.den ^ k * k.factorial : ℕ) : ℚ) := by
    rw [ascPochhammer_eval_rat_eq a k]
    dsimp only [P]
    push_cast
    ring
  by_cases hP : P = 0
  · refine ⟨0, ?_⟩
    simp [hval, hP]
  have hnz : ∀ j < k, a.num + (j : ℤ) * a.den ≠ 0 := fun j hj hzero ↦
    hP (Finset.prod_eq_zero (Finset.mem_range.mpr hj) hzero)
  have hdvd : a.den ^ k * k.factorial ∣ muNat n a * P.natAbs := by
    rw [← Nat.factorization_prime_le_iff_dvd
      (mul_ne_zero (pow_ne_zero k a.den_nz) k.factorial_ne_zero)
      (mul_ne_zero (muNat_ne_zero n a) (Int.natAbs_ne_zero.mpr hP))]
    intro q hq
    rw [Nat.factorization_mul (pow_ne_zero k a.den_nz) k.factorial_ne_zero,
      Nat.factorization_mul (muNat_ne_zero n a) (Int.natAbs_ne_zero.mpr hP),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    by_cases hqa : q ∣ a.den
    · have hq_mem : q ∈ a.den.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqa, a.den_nz⟩
      have hmu_ge : n * a.den.factorization q + n / (q - 1) ≤ (muNat n a).factorization q := by
        rw [muNat_def, Nat.factorization_mul (pow_ne_zero n a.den_nz)
          (Finset.prod_ne_zero_iff.mpr fun p hp ↦
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        have hdvd_prod : q ^ (n / (q - 1)) ∣ ∏ p ∈ a.den.primeFactors, p ^ (n / (p - 1)) :=
          Finset.dvd_prod_of_mem _ hq_mem
        have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero)
          (Finset.prod_ne_zero_iff.mpr fun p hp ↦
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).mpr hdvd_prod q
        simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          hq.factorization_self, mul_one] at hle
        omega
      have hk_mul : k * a.den.factorization q ≤ n * a.den.factorization q :=
        Nat.mul_le_mul_right _ hkn
      have hk_fact : k.factorial.factorization q ≤ n / (q - 1) :=
        (Nat.factorization_factorial_le_div_pred hq k).trans (Nat.div_le_div_right hkn)
      omega
    · have hden0 : a.den.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqa
      rw [hden0, mul_zero, zero_add]
      have hP_natAbs :
          P.natAbs = ∏ j ∈ Finset.range k, (a.num + (j : ℤ) * a.den).natAbs := by
        simp [P, Int.natAbs_prod]
      have hP_fact :
          P.natAbs.factorization q =
            ∑ j ∈ Finset.range k, (a.num + (j : ℤ) * a.den).natAbs.factorization q := by
        rw [hP_natAbs, Nat.factorization_prod_apply fun j hj ↦
          Int.natAbs_ne_zero.mpr (hnz j (Finset.mem_range.mp hj))]
      let B : ℕ :=
        (Finset.range k).sup (fun j ↦ Nat.log q (a.num + (j : ℤ) * a.den).natAbs) +
          Nat.log q k + 1
      have hB_k : Nat.log q k < B := by omega
      have hB_j : ∀ j ∈ Finset.range k,
          (a.num + (j : ℤ) * a.den).natAbs < q ^ B := fun j hj ↦ by
        have hle : Nat.log q (a.num + (j : ℤ) * a.den).natAbs ≤
            (Finset.range k).sup (fun i : ℕ ↦ Nat.log q (a.num + (i : ℤ) * a.den).natAbs) :=
          Finset.le_sup (f := fun i : ℕ ↦ Nat.log q (a.num + (i : ℤ) * a.den).natAbs) hj
        exact Nat.lt_pow_of_log_lt hq.one_lt (by omega)
      rw [Nat.factorization_factorial hq hB_k, hP_fact]
      have hP_sum :
          ∑ j ∈ Finset.range k, (a.num + (j : ℤ) * a.den).natAbs.factorization q =
            ∑ s ∈ Finset.Ico 1 B,
              ((Finset.range k).filter
                fun j : ℕ ↦ q ^ s ∣ (a.num + (j : ℤ) * a.den).natAbs).card := by
        have hterm : ∀ j ∈ Finset.range k,
            (a.num + (j : ℤ) * a.den).natAbs.factorization q =
              ∑ s ∈ Finset.Ico 1 B,
                if q ^ s ∣ (a.num + (j : ℤ) * a.den).natAbs then 1 else 0 := fun j hj ↦ by
          rw [Nat.factorization_eq_card_pow_dvd_of_lt hq
            (Int.natAbs_pos.mpr (hnz j (Finset.mem_range.mp hj))) (hB_j j hj),
            Finset.card_filter]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.card_filter]
      rw [hP_sum]
      refine le_trans (Finset.sum_le_sum fun s _ ↦
        card_filter_dvd_int_add_mul_ge a.num hq hqa k s) ?_
      exact Nat.le_add_left _ _
  have hdvd_int : ((a.den ^ k * k.factorial : ℕ) : ℤ) ∣ (muNat n a : ℤ) * P := by
    rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
    exact Int.natCast_dvd.mpr hdvd
  obtain ⟨m, hm⟩ := hdvd_int
  refine ⟨m, ?_⟩
  have hm' : (muNat n a : ℚ) * (P : ℚ) = ((a.den ^ k * k.factorial : ℕ) : ℚ) * (m : ℚ) := by
    exact_mod_cast hm
  have hden_ne : ((a.den ^ k * k.factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero k a.den_nz) k.factorial_ne_zero)
  rw [hval]
  push_cast
  rw [hm']
  push_cast
  field_simp

theorem beukers_ascPochhammer_div_factorial_den_eq_one (a : ℚ) {k n : ℕ} (hkn : k ≤ n) :
    ((muNat n a : ℚ) * ((ascPochhammer ℚ k).eval a / (k.factorial : ℚ))).den = 1 := by
  obtain ⟨m, hm⟩ := beukers_ascPochhammer_div_factorial_int a hkn
  rw [hm, Rat.den_intCast]

theorem muNat_mul_genBinom_int (a : ℚ) {k n : ℕ} (hkn : k ≤ n) :
    ∃ m : ℤ, (muNat n a : ℚ) *
      ((-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval (-a) / (k.factorial : ℚ)) = m := by
  obtain ⟨m, hm⟩ := beukers_ascPochhammer_div_factorial_int (-a) hkn
  rw [muNat_neg] at hm
  refine ⟨(-1 : ℤ) ^ k * m, ?_⟩
  have heq :
      (muNat n a : ℚ) * ((-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval (-a) / (k.factorial : ℚ)) =
        (-1 : ℚ) ^ k * ((muNat n a : ℚ) * ((ascPochhammer ℚ k).eval (-a) / (k.factorial : ℚ))) := by
    ring
  rw [heq, hm]
  push_cast
  ring

end ArithmeticProgressionCounting

/-! ### 4. Unconditional Pochhammer-Ratio Denominator Estimates -/

section PochhammerDenominatorBounds

/-- Common denominator of a finite finset of rational numbers:
$\mathrm{den}(S) = \mathrm{lcm}_{x \in S} \mathrm{den}(x)$. -/
def ratSetDen (S : Finset ℚ) : ℕ :=
  S.lcm Rat.den

theorem ratSetDen_def (S : Finset ℚ) : ratSetDen S = S.lcm Rat.den := by rfl

theorem ratSetDen_pos (S : Finset ℚ) : 0 < ratSetDen S := by
  rw [ratSetDen_def, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro x _
  exact x.den_nz

theorem ratSetDen_ne_zero (S : Finset ℚ) : ratSetDen S ≠ 0 :=
  (ratSetDen_pos S).ne'

theorem den_dvd_ratSetDen {S : Finset ℚ} {x : ℚ} (hx : x ∈ S) :
    x.den ∣ ratSetDen S :=
  Finset.dvd_lcm hx

theorem ratSetDen_mul_int {S : Finset ℚ} {x : ℚ} (hx : x ∈ S) :
    ∃ m : ℤ, (ratSetDen S : ℚ) * x = m := by
  obtain ⟨k, hk⟩ := den_dvd_ratSetDen hx
  refine ⟨(k : ℤ) * x.num, ?_⟩
  have h1 : (ratSetDen S : ℚ) = (x.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  conv_lhs => rhs; rw [← Rat.num_div_den x]
  rw [h1]
  push_cast
  field_simp

theorem ratSetDen_dvd_of_forall_mul_int {S : Finset ℚ} {D : ℕ}
    (hD : ∀ x ∈ S, ∃ m : ℤ, (D : ℚ) * x = m) :
    ratSetDen S ∣ D := by
  rw [ratSetDen_def, Finset.lcm_dvd_iff]
  intro x hx
  obtain ⟨m, hm⟩ := hD x hx
  have h1 : (D : ℚ) * (x.num : ℚ) = (m : ℚ) * (x.den : ℚ) := by
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    calc
      (D : ℚ) * (x.num : ℚ) = ((D : ℚ) * ((x.num : ℚ) / (x.den : ℚ))) * (x.den : ℚ) := by
        field_simp
      _ = ((D : ℚ) * x) * (x.den : ℚ) := by rw [Rat.num_div_den]
      _ = (m : ℚ) * (x.den : ℚ) := by rw [hm]
  have hint : (D : ℤ) * x.num = m * (x.den : ℤ) := by exact_mod_cast h1
  have hdvd_nat : x.den ∣ D * x.num.natAbs := by
    rw [← Int.natAbs_natCast D, ← Int.natAbs_mul]
    exact Int.natCast_dvd.mp ⟨m, by rw [hint, mul_comm]⟩
  exact x.reduced.symm.dvd_of_dvd_mul_right hdvd_nat

/-- Integrality of inverted ascending Pochhammer factors scaled by `Nat.lcmUpto`: if $b \in
\mathbb{Q}$ satisfies $b + j \neq 0$ for all $j \in \mathbb{N}$ and $0 \le k \le n$, then
$\mathrm{lcm}(1, \dots, |\mathrm{num}(b)| + n\,\mathrm{den}(b)) \cdot \frac{k!}{(b)_k}$
is an integer. -/
theorem factorial_div_ascPochhammer_mul_lcmUpto_int
    (b : ℚ) (hb : ∀ j : ℕ, b + (j : ℚ) ≠ 0) {k n : ℕ} (hkn : k ≤ n) :
    ∃ m : ℤ, (Nat.lcmUpto (b.num.natAbs + n * b.den) : ℚ) *
      ((k.factorial : ℚ) / (ascPochhammer ℚ k).eval b) = m := by
  let P : ℤ := ∏ j ∈ Finset.range k, (b.num + (j : ℤ) * b.den)
  have hnz : ∀ j < k, b.num + (j : ℤ) * b.den ≠ 0 := fun j _ hzero ↦ by
    apply hb j
    have hb_eq : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have hden0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    rw [hb_eq]
    have hnum_eq : (b.num : ℚ) + (j : ℚ) * (b.den : ℚ) = 0 := by exact_mod_cast hzero
    field_simp
    linear_combination hnum_eq
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦ hnz j (Finset.mem_range.mp hj)
  have hval :
      (Nat.lcmUpto (b.num.natAbs + n * b.den) : ℚ) *
        ((k.factorial : ℚ) / (ascPochhammer ℚ k).eval b) =
        ((Nat.lcmUpto (b.num.natAbs + n * b.den) * b.den ^ k * k.factorial : ℕ) : ℚ) /
          (P : ℚ) := by
    rw [ascPochhammer_eval_rat_eq b k]
    have hP0 : (P : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hP_ne
    have hden0 : ((b.den ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k b.den_nz)
    dsimp only [P]
    push_cast
    have hprod_comm :
        (∏ x ∈ Finset.range k, ((b.num : ℚ) + (x : ℚ) * (b.den : ℚ))) =
          ∏ x ∈ Finset.range k, ((b.num : ℚ) + (b.den : ℚ) * (x : ℚ)) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hprod_comm]
    field_simp
  let L := Nat.lcmUpto (b.num.natAbs + n * b.den)
  have hdvd : P.natAbs ∣ L * b.den ^ k * k.factorial := by
    rw [← Nat.factorization_prime_le_iff_dvd (Int.natAbs_ne_zero.mpr hP_ne)
      (mul_ne_zero (mul_ne_zero (Nat.lcmUpto_ne_zero _) (pow_ne_zero k b.den_nz))
        k.factorial_ne_zero)]
    intro q hq
    rw [Nat.factorization_mul (mul_ne_zero (Nat.lcmUpto_ne_zero _) (pow_ne_zero k b.den_nz))
      k.factorial_ne_zero, Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (pow_ne_zero k b.den_nz),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_lcmUpto _ hq]
    have hP_natAbs :
        P.natAbs = ∏ j ∈ Finset.range k, (b.num + (j : ℤ) * b.den).natAbs := by
      simp [P, Int.natAbs_prod]
    have hP_fact :
        P.natAbs.factorization q =
          ∑ j ∈ Finset.range k, (b.num + (j : ℤ) * b.den).natAbs.factorization q := by
      rw [hP_natAbs, Nat.factorization_prod_apply fun j hj ↦
        Int.natAbs_ne_zero.mpr (hnz j (Finset.mem_range.mp hj))]
    by_cases hqb : q ∣ b.den
    · have hP0 : P.natAbs.factorization q = 0 := by
        rw [hP_fact]
        refine Finset.sum_eq_zero fun j _ ↦ Nat.factorization_eq_zero_of_not_dvd fun hdvd_j ↦ ?_
        have hdvd_int : (q : ℤ) ∣ b.num + (j : ℤ) * b.den := Int.natCast_dvd.mpr hdvd_j
        have hdvd_jb : (q : ℤ) ∣ (j : ℤ) * b.den :=
          dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hqb) _
        have hdvd_num : (q : ℤ) ∣ b.num := (dvd_add_left hdvd_jb).mp hdvd_int
        have hq_nat_num : q ∣ b.num.natAbs := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hdvd_num)
        exact hq.not_dvd_one (b.reduced ▸ Nat.dvd_gcd hq_nat_num hqb)
      omega
    · set M := b.num.natAbs + n * b.den
      have hM_bound : ∀ j < k, (b.num + (j : ℤ) * b.den).natAbs ≤ M := fun j hj ↦ by
        have h1 : (b.num + (j : ℤ) * b.den).natAbs ≤ b.num.natAbs + ((j : ℤ) * b.den).natAbs :=
          Int.natAbs_add_le _ _
        have h2 : ((j : ℤ) * b.den).natAbs = j * b.den := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        have h3 : j * b.den ≤ n * b.den := Nat.mul_le_mul_right b.den (hj.le.trans hkn)
        omega
      let B : ℕ := Nat.log q M + 1
      have hB_k : Nat.log q k < B := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [B]
        have hk_le_M : k ≤ M := by
          have hk_le_nb : k ≤ n * b.den := by
            calc
              k ≤ n * 1 := by omega
              _ ≤ n * b.den := Nat.mul_le_mul_left n b.pos
          omega
        exact (Nat.log_mono_right hk_le_M).trans_lt (Nat.lt_add_one _)
      have hB_j : ∀ j ∈ Finset.range k,
          (b.num + (j : ℤ) * b.den).natAbs < q ^ B := fun j hj ↦
        Nat.lt_pow_of_log_lt hq.one_lt
          ((Nat.log_mono_right (hM_bound j (Finset.mem_range.mp hj))).trans_lt (Nat.lt_add_one _))
      have hP_sum :
          P.natAbs.factorization q =
            ∑ s ∈ Finset.Ico 1 B,
              ((Finset.range k).filter
                fun j : ℕ ↦ q ^ s ∣ (b.num + (j : ℤ) * b.den).natAbs).card := by
        rw [hP_fact]
        have hterm : ∀ j ∈ Finset.range k,
            (b.num + (j : ℤ) * b.den).natAbs.factorization q =
              ∑ s ∈ Finset.Ico 1 B,
                if q ^ s ∣ (b.num + (j : ℤ) * b.den).natAbs then 1 else 0 := fun j hj ↦ by
          rw [Nat.factorization_eq_card_pow_dvd_of_lt hq
            (Int.natAbs_pos.mpr (hnz j (Finset.mem_range.mp hj))) (hB_j j hj),
            Finset.card_filter]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.card_filter]
      rw [hP_sum, Nat.factorization_factorial hq hB_k]
      have hsum_le :
          ∑ s ∈ Finset.Ico 1 B,
            ((Finset.range k).filter
              fun j : ℕ ↦ q ^ s ∣ (b.num + (j : ℤ) * b.den).natAbs).card ≤
          ∑ s ∈ Finset.Ico 1 B, (k / q ^ s + 1) :=
        Finset.sum_le_sum fun s _ ↦ card_filter_dvd_int_add_mul_le b.num hq hqb k s
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum_le
      omega
  have hdiv_int : P ∣ ((L * b.den ^ k * k.factorial : ℕ) : ℤ) := by
    rw [← Int.natAbs_dvd]
    exact Int.natCast_dvd.mpr hdvd
  obtain ⟨m, hm⟩ := hdiv_int
  refine ⟨m, ?_⟩
  have hm' : ((L * b.den ^ k * k.factorial : ℕ) : ℚ) = (P : ℚ) * (m : ℚ) := by
    exact_mod_cast hm
  have hP0 : (P : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hP_ne
  rw [hval]
  dsimp only [L] at hm' ⊢
  rw [hm']
  field_simp

/-- Common denominator $D_n(a, b) = \mathrm{den}\bigl((a)_0/(b)_0, \dots, (a)_n/(b)_n\bigr)$. -/
noncomputable def pochhammerRatioDen (a b : ℚ) (n : ℕ) : ℕ :=
  ratSetDen ((Finset.range (n + 1)).image fun k ↦
    (ascPochhammer ℚ k).eval a / (ascPochhammer ℚ k).eval b)

theorem pochhammerRatioDen_def (a b : ℚ) (n : ℕ) :
    pochhammerRatioDen a b n =
      ratSetDen ((Finset.range (n + 1)).image fun k ↦
        (ascPochhammer ℚ k).eval a / (ascPochhammer ℚ k).eval b) := by rfl

theorem pochhammerRatioDen_pos (a b : ℚ) (n : ℕ) : 0 < pochhammerRatioDen a b n :=
  ratSetDen_pos _

theorem pochhammerRatioDen_ne_zero (a b : ℚ) (n : ℕ) : pochhammerRatioDen a b n ≠ 0 :=
  (pochhammerRatioDen_pos a b n).ne'

theorem pochhammerRatioDen_dvd_muNat_mul_lcmUpto
    (a b : ℚ) (hb : ∀ j : ℕ, b + (j : ℚ) ≠ 0) (n : ℕ) :
    pochhammerRatioDen a b n ∣ muNat n a * Nat.lcmUpto (b.num.natAbs + n * b.den) := by
  rw [pochhammerRatioDen_def]
  refine ratSetDen_dvd_of_forall_mul_int fun x hx ↦ ?_
  rw [Finset.mem_image] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨m₁, hm₁⟩ := beukers_ascPochhammer_div_factorial_int a hkn
  obtain ⟨m₂, hm₂⟩ := factorial_div_ascPochhammer_mul_lcmUpto_int b hb hkn
  refine ⟨m₁ * m₂, ?_⟩
  have hfact_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  calc
    ((muNat n a * Nat.lcmUpto (b.num.natAbs + n * b.den) : ℕ) : ℚ) *
        ((ascPochhammer ℚ k).eval a / (ascPochhammer ℚ k).eval b)
      = ((muNat n a : ℚ) * ((ascPochhammer ℚ k).eval a / (k.factorial : ℚ))) *
          ((Nat.lcmUpto (b.num.natAbs + n * b.den) : ℚ) *
            ((k.factorial : ℚ) / (ascPochhammer ℚ k).eval b)) := by
          push_cast; field_simp
    _ = (m₁ : ℚ) * (m₂ : ℚ) := by rw [hm₁, hm₂]
    _ = ((m₁ * m₂ : ℤ) : ℚ) := by push_cast; ring

/-- Unconditional upper bound for $D_n(a, b)$ via Beukers' denominator $\mu_n(a)$ and
Chebyshev's bound $\mathrm{lcm}(1, \dots, m) \le 4^m$ (`Nat.lcmUpto_le_four_pow`):
$$\log D_n(a, b) \le n \log \mu(a) + \log 4 \cdot (|\mathrm{num}(b)| + n\,\mathrm{den}(b)).$$ -/
theorem log_pochhammerRatioDen_le
    (a b : ℚ) (hb : ∀ j : ℕ, b + (j : ℚ) ≠ 0) (n : ℕ) :
    Real.log (pochhammerRatioDen a b n) ≤
      n * Real.log (muRat a) + Real.log 4 * (b.num.natAbs + n * b.den) := by
  set M := b.num.natAbs + n * b.den
  set L := Nat.lcmUpto M
  have hdvd := pochhammerRatioDen_dvd_muNat_mul_lcmUpto a b hb n
  have hle_nat : pochhammerRatioDen a b n ≤ muNat n a * L :=
    Nat.le_of_dvd (mul_pos (muNat_pos n a) (Nat.lcmUpto_pos _)) hdvd
  have hle_real : (pochhammerRatioDen a b n : ℝ) ≤ (muNat n a : ℝ) * (L : ℝ) := by
    exact_mod_cast hle_nat
  have hlog_mul :
      Real.log (pochhammerRatioDen a b n) ≤ Real.log (muNat n a) + Real.log L := by
    calc
      Real.log (pochhammerRatioDen a b n) ≤ Real.log ((muNat n a : ℝ) * (L : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (pochhammerRatioDen_pos a b n)) hle_real
      _ = Real.log (muNat n a) + Real.log L :=
        Real.log_mul (Nat.cast_ne_zero.mpr (muNat_ne_zero n a))
          (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero _))
  have hmu := log_muNat_le n a
  have hlcm_real : (L : ℝ) ≤ (4 : ℝ) ^ M := by
    exact_mod_cast Nat.lcmUpto_le_four_pow M
  have hlog_L : Real.log L ≤ Real.log 4 * (b.num.natAbs + n * b.den) := by
    calc
      Real.log L ≤ Real.log ((4 : ℝ) ^ M) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos M)) hlcm_real
      _ = (M : ℝ) * Real.log 4 := Real.log_pow 4 M
      _ = Real.log 4 * (b.num.natAbs + n * b.den) := by
        simp only [M, Nat.cast_add, Nat.cast_mul]; ring
  linarith

end PochhammerDenominatorBounds

end PaperLib.Pochhammer
