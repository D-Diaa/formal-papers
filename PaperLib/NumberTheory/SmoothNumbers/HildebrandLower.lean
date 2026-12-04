module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import PaperLib.NumberTheory.SmoothNumbers.Asymptotics
public import PaperLib.NumberTheory.SmoothNumbers.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree

/-!
# Hildebrand-Type Dickman Lower Bounds for Completely Multiplicative Functions

This module establishes unconditional (under standard Lean axioms) Hildebrand-type Dickman lower
bounds for partial sums
$\sum_{1 \le n \le x} g(n)$ of nonnegative `1`-bounded completely multiplicative arithmetic
functions $g : \mathbb{N} \to \mathbb{R}$, together with two-sided Euler-product comparison bounds
and specializations to $P$-factored integer counts `Nat.factoredNumbersIcc`:
* the prime-set indicator `ArithmeticFunction.primeSetIndicator` ($g(n) = 1_{\forall p \mid n,\,
  p \in P}$ for $n \ge 1$), its complete multiplicativity, and concrete evaluation witnesses;
* two-sided comparison between the finite Euler ratio
  $\prod_{p \le x} (1 - 1 / p)(1 - g(p) / p)^{-1}$ and $\exp(-\sum_{p \le x} (1 - g(p)) / p)$;
* the unconditional Dickman lower bounds
  $$\sum_{1 \le n \le x} g(n) \ge c x \rho\Bigl(K \exp\Bigl(\sum_{p \le x}
    \frac{1 - g(p)}{p}\Bigr)\Bigr)$$
  and
  $$\sum_{1 \le n \le x} g(n) \ge c x \left(\prod_{p \le x}
    \Bigl(1 - \frac{1}{p}\Bigr)\Bigl(1 - \frac{g(p)}{p}\Bigr)^{-1}\right)
    \sigma_-\Bigl(K \exp\Bigl(\sum_{p \le x} \frac{1 - g(p)}{p}\Bigr)\Bigr)$$
  valid uniformly for all $x \ge 1$ and all completely multiplicative $g$ with
  $0 \le g(p) \le 1$ on primes, proved by strong induction via the log-weighted prime recurrence,
  Chebyshev--PNT dyadic prime sums, and Mertens' first and second estimates;
* specialization to `Nat.factoredNumbersIcc P ⌊x⌋₊`.

## Main declarations

- `ArithmeticFunction.primeSetIndicator`,
  `ArithmeticFunction.isCompletelyMultiplicative_primeSetIndicator`: completely multiplicative `0-1`
  indicator of integers factored into a prescribed prime set
- `ArithmeticFunction.prod_one_sub_inv_mul_inv_le_exp_neg_sum`,
  `ArithmeticFunction.exp_neg_one_sub_sum_le_prod_one_sub_inv_mul_inv`: two-sided Euler-product
  bounds in terms of $\sum_{p \le x} (1 - g(p)) / p$
- `ArithmeticFunction.exists_sum_completelyMultiplicative_ge_dickmanRho`,
  `ArithmeticFunction.exists_sum_completelyMultiplicative_ge_dickmanSigmaMinus`: Hildebrand-type
  Dickman lower bounds for nonnegative `1`-bounded completely multiplicative functions
- `Nat.exists_card_factoredNumbersIcc_ge_dickmanRho`,
  `Nat.exists_card_factoredNumbersIcc_ge_dickmanSigmaMinus`: specialization to $P$-factored integer
  counts
-/

@[expose] public section

open Finset

namespace ArithmeticFunction

/-! ### Prime-Set Indicator Arithmetic Function and Two-Sided Euler-Product Bounds -/

/-- The completely multiplicative `0-1` arithmetic function equal to `1` on positive integers whose
prime factors all belong to `P`, and `0` otherwise. -/
noncomputable def primeSetIndicator (P : Set ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ by
    classical
    exact if n = 0 then 0 else if ∀ p ∈ n.primeFactors, p ∈ P then 1 else 0,
  by simp⟩

/-- Explicit evaluation of `ArithmeticFunction.primeSetIndicator` on `n : ℕ`. -/
theorem primeSetIndicator_def {P : Set ℕ} [DecidablePred (· ∈ P)] (n : ℕ) :
    primeSetIndicator P n =
      if n = 0 then 0 else if ∀ p ∈ n.primeFactors, p ∈ P then 1 else 0 := by
  classical change (if n = 0 then (0 : ℝ) else _) = _; congr

/-- Evaluation of `ArithmeticFunction.primeSetIndicator` on nonzero `n`. -/
theorem primeSetIndicator_apply_of_ne_zero {P : Set ℕ} [DecidablePred (· ∈ P)] {n : ℕ}
    (hn : n ≠ 0) :
    primeSetIndicator P n = if ∀ p ∈ n.primeFactors, p ∈ P then 1 else 0 := by
  rw [primeSetIndicator_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)]

@[simp, grind =]
theorem primeSetIndicator_one (P : Set ℕ) : primeSetIndicator P 1 = 1 := by
  classical rw [primeSetIndicator_apply_of_ne_zero one_ne_zero]; simp

theorem primeSetIndicator_prime {P : Set ℕ} [DecidablePred (· ∈ P)] {p : ℕ} (hp : p.Prime) :
    primeSetIndicator P p = if p ∈ P then 1 else 0 := by
  rw [primeSetIndicator_apply_of_ne_zero hp.ne_zero, hp.primeFactors]; simp

/-- `ArithmeticFunction.primeSetIndicator P` is completely multiplicative for every `P : Set ℕ`. -/
theorem isCompletelyMultiplicative_primeSetIndicator (P : Set ℕ) :
    (primeSetIndicator P).IsCompletelyMultiplicative := by
  classical
  refine IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨primeSetIndicator_one P,
    fun {m n} hm hn ↦ ?_⟩
  rw [primeSetIndicator_apply_of_ne_zero (mul_ne_zero hm hn),
    primeSetIndicator_apply_of_ne_zero hm, primeSetIndicator_apply_of_ne_zero hn,
    Nat.primeFactors_mul hm hn]
  by_cases hmP : ∀ p ∈ m.primeFactors, p ∈ P <;> by_cases hnP : ∀ p ∈ n.primeFactors, p ∈ P
  · simp only [eq_true (show ∀ p ∈ m.primeFactors ∪ n.primeFactors, p ∈ P from
      fun p hp ↦ (Finset.mem_union.mp hp).elim (hmP p) (hnP p)), eq_true hmP, eq_true hnP,
      ↓reduceIte, mul_one]
  · simp only [eq_false (show ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, p ∈ P from
      fun h ↦ hnP fun p hp ↦ h p (Finset.mem_union_right _ hp)), eq_true hmP, eq_false hnP,
      ↓reduceIte, mul_zero]
  · simp only [eq_false (show ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, p ∈ P from
      fun h ↦ hmP fun p hp ↦ h p (Finset.mem_union_left _ hp)), eq_false hmP, ↓reduceIte, zero_mul]
  · simp only [eq_false (show ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, p ∈ P from
      fun h ↦ hmP fun p hp ↦ h p (Finset.mem_union_left _ hp)), eq_false hmP, ↓reduceIte, zero_mul]

theorem primeSetIndicator_mem_Icc (P : Set ℕ) (n : ℕ) :
    0 ≤ primeSetIndicator P n ∧ primeSetIndicator P n ≤ 1 := by
  classical rw [primeSetIndicator_def]; split_ifs <;> norm_num

/-- Concrete non-vacuity witness: `primeSetIndicator {2, 3}` evaluates to `1` at `12` and `0` at
`10`. -/
theorem primeSetIndicator_pair_twelve_and_ten :
    primeSetIndicator ({2, 3} : Set ℕ) 12 = 1 ∧
      primeSetIndicator ({2, 3} : Set ℕ) 10 = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [primeSetIndicator_apply_of_ne_zero (by decide)]
    have h12 : ∀ p ∈ (12 : ℕ).primeFactors, p ∈ ({2, 3} : Set ℕ) := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hdiv := Nat.dvd_of_mem_primeFactors hp
      have := Nat.le_of_dvd (by decide) hdiv; have := hp_pr.two_le
      interval_cases p <;>
        first | exact absurd hp_pr (by decide) | exact absurd hdiv (by decide) | simp
    simp only [eq_true h12, ↓reduceIte]
  · rw [primeSetIndicator_apply_of_ne_zero (by decide)]
    have h10 : ¬ ∀ p ∈ (10 : ℕ).primeFactors, p ∈ ({2, 3} : Set ℕ) := fun hall ↦ by
      have := hall 5 (Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩); simp at this
    simp only [eq_false h10, ↓reduceIte]

/-- Every completely multiplicative arithmetic function `g : ArithmeticFunction ℝ` satisfying
`0 ≤ g p ≤ 1` on primes satisfies `0 ≤ g n ≤ 1` for all `n ≥ 1`. -/
theorem apply_mem_Icc_of_isCompletelyMultiplicative {g : ArithmeticFunction ℝ}
    (hg : g.IsCompletelyMultiplicative) (hb : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ g n ∧ g n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | _
    · rw [hg.map_one]; exact ⟨zero_le_one, le_rfl⟩
    · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
      obtain ⟨hgp0, hgp1⟩ := hb m.minFac hp
      obtain ⟨hgm0, hgm1⟩ := ih (m / m.minFac) (Nat.div_lt_self (by omega) hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos)
      rw [← Nat.mul_div_cancel' hdvd, hg.map_mul]
      exact ⟨mul_nonneg hgp0 hgm0, (mul_le_of_le_one_left hgm0 hgp1).trans hgm1⟩

private lemma prod_le_prod_of_nonneg {s : Finset ℕ} {f h : ℕ → ℝ}
    (hf0 : ∀ p ∈ s, 0 ≤ f p) (hfh : ∀ p ∈ s, f p ≤ h p) :
    ∏ p ∈ s, f p ≤ ∏ p ∈ s, h p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfh a (Finset.mem_insert_self a s))
      (ih (fun p hp ↦ hf0 p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hfh p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp ↦ hf0 p (Finset.mem_insert_of_mem hp))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfh a (Finset.mem_insert_self a s)))

/-- Upper Euler-product comparison: for any `g : ArithmeticFunction ℝ` with `0 ≤ g p ≤ 1` on primes
and any `x : ℝ`,
$$\prod_{p \le x} \Bigl(1 - \frac{1}{p}\Bigr)\Bigl(1 - \frac{g(p)}{p}\Bigr)^{-1}
  \le \exp\Bigl(-\sum_{p \le x} \frac{1 - g(p)}{p}\Bigr).$$ -/
theorem prod_one_sub_inv_mul_inv_le_exp_neg_sum {g : ArithmeticFunction ℝ}
    (hb : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1) (x : ℝ) :
    (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) * (1 - g p / (p : ℝ))⁻¹) ≤
      Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod_of_nonneg (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hp_pr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    obtain ⟨_, hgp1⟩ := hb p hp_pr
    exact mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
      (inv_nonneg.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))).le)
  · have hp_pr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    obtain ⟨hgp0, hgp1⟩ := hb p hp_pr
    set w : ℝ := 1 - g p
    have hrat_le : (1 - 1 / (p : ℝ)) * (1 - g p / (p : ℝ))⁻¹ ≤ 1 - w / (p : ℝ) := by
      rw [mul_inv_le_iff₀ (sub_pos.mpr ((div_lt_one hp_pos).mpr (by linarith)))]
      have hdiff : (1 - w / (p : ℝ)) * (1 - g p / (p : ℝ)) - (1 - 1 / (p : ℝ)) =
          w * (1 - w) / (p : ℝ) ^ 2 := by dsimp [w]; field_simp [hp_pos.ne']; ring
      linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hgp1) (by linarith : 0 ≤ 1 - w))
        (sq_nonneg (p : ℝ))]
    exact hrat_le.trans (by linarith [Real.add_one_le_exp (-(w / (p : ℝ)))])

private lemma sum_Icc_inv_mul_sub_one {a M : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ k ∈ Finset.Icc (a + 1) M, 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (a : ℝ) - 1 / (M : ℝ) := by
  induction M, haM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (ha.trans hm)
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    push_cast at hm1 ⊢; field_simp [hm0.ne', hm1.ne']; ring

/-- Lower Euler-product comparison: for any `g : ArithmeticFunction ℝ` with `0 ≤ g p ≤ 1` on primes
and any `x : ℝ`,
$$\exp\Bigl(-1 - \sum_{p \le x} \frac{1 - g(p)}{p}\Bigr) \le
  \prod_{p \le x} \Bigl(1 - \frac{1}{p}\Bigr)\Bigl(1 - \frac{g(p)}{p}\Bigr)^{-1}.$$ -/
theorem exp_neg_one_sub_sum_le_prod_one_sub_inv_mul_inv {g : ArithmeticFunction ℝ}
    (hb : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1) (x : ℝ) :
    Real.exp (-1 - ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ)) ≤
      ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) * (1 - g p / (p : ℝ))⁻¹ := by
  have htel_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_Icc.mpr
      ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩) fun k hk _ ↦ ?_).trans ?_
    · have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (Finset.mem_Icc.mp hk).1
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    · rcases ⌊x⌋₊ with _ | m
      · simp
      · rw [sum_Icc_inv_mul_sub_one le_rfl (Nat.succ_pos m), Nat.cast_one, div_one]
        linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]
  have hsum_le : -1 - ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, -(1 - g p) / ((p : ℝ) - 1) := by
    have hid : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / ((p : ℝ) - 1) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.mem_primesLE.mp hp).2.two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    have hle1 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans htel_le
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.mem_primesLE.mp hp).2.two_le
      exact mul_le_of_le_one_left (div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith)))
        (sub_le_self _ (hb p (Nat.mem_primesLE.mp hp).2).1)
    have hneg : ∑ p ∈ Nat.primesLE ⌊x⌋₊, -(1 - g p) / ((p : ℝ) - 1) =
        -∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / ((p : ℝ) - 1) := by
      simp_rw [neg_div, Finset.sum_neg_distrib]
    linarith
  refine (Real.exp_le_exp.mpr hsum_le).trans ?_
  rw [Real.exp_sum]
  refine prod_le_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
  have hp_pr := (Nat.mem_primesLE.mp hp).2
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp_pr.two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  set w : ℝ := 1 - g p
  have hrat_eq : (1 - 1 / (p : ℝ)) * (1 - g p / (p : ℝ))⁻¹ = (1 + w / ((p : ℝ) - 1))⁻¹ := by
    dsimp [w]; field_simp [hp_pos.ne', hp1_pos.ne', show (p : ℝ) - g p ≠ 0 by
      linarith [(hb p hp_pr).2]]; ring
  rw [hrat_eq, show -w / ((p : ℝ) - 1) = -(w / ((p : ℝ) - 1)) by ring, Real.exp_neg]
  have hw0 : 0 ≤ w := sub_nonneg.mpr (hb p hp_pr).2
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (w / ((p : ℝ) - 1))])

/-! ### Auxiliary Estimates for Step A (Small Defect) and Step B (Log-Weighted Prime Inequality) -/

private lemma one_sub_sum_one_sub_le_prod {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1) : 1 - ∑ p ∈ s, (1 - f p) ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs_mem : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1 := fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
    have hP1 : ∏ p ∈ s, f p ≤ 1 := (prod_le_prod_of_nonneg (fun p hp ↦ (hs_mem p hp).1)
      (fun p hp ↦ (hs_mem p hp).2)).trans_eq (by simp)
    nlinarith [ih hs_mem, mul_nonneg (sub_nonneg.mpr (hf a (Finset.mem_insert_self a s)).2)
      (sub_nonneg.mpr hP1)]

private lemma map_eq_prod_primeFactors_of_squarefree {g : ArithmeticFunction ℝ}
    (hg : g.IsCompletelyMultiplicative) {n : ℕ} (hsq : Squarefree n) :
    g n = ∏ p ∈ n.primeFactors, g p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  induction n.primeFactors using Finset.induction_on with
  | empty => simp [hg.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hg.map_mul, ih]

private lemma card_filter_dvd_Icc_le (N m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc 1 N).filter (fun n ↦ m ∣ n)).card ≤ N / m := by
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ m ∣ n) ⊆
      (Finset.Icc 1 (N / m)).image (m * ·) := fun n hn ↦ by
    obtain ⟨hnI, k, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp at hn1
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
      ⟨hk1, (Nat.le_div_iff_mul_le hm).mpr (mul_comm k m ▸ hnN)⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma card_filter_squarefree_ge_quarter {x : ℝ} (hx : 10 ≤ x) :
    x / 4 ≤ (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) := by
  classical
  set N := ⌊x⌋₊
  have hN10 : 10 ≤ N := (Nat.le_floor_iff (by linarith)).mpr hx
  have hpart : (((Finset.Icc 1 N).filter Squarefree).card : ℝ) +
      (((Finset.Icc 1 N).filter (fun n ↦ ¬ Squarefree n)).card : ℝ) = (N : ℝ) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]; simp
  have hbad_sub : (Finset.Icc 1 N).filter (fun n ↦ ¬ Squarefree n) ⊆
      ((Finset.Icc 2 N).filter Nat.Prime).biUnion
        (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ^ 2 ∣ n)) := fun n hn ↦ by
    obtain ⟨hnI, hnsq⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    have ⟨p, hp, hp2n⟩ : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n := by
      by_contra hall; apply hnsq; rw [Nat.squarefree_iff_prime_squarefree]
      exact fun p hp hdiv ↦ hall ⟨p, hp, by simpa [sq] using hdiv⟩
    have hp2_le : p ^ 2 ≤ N := (Nat.le_of_dvd hn1 hp2n).trans hnN
    exact Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by nlinarith [hp.two_le]⟩, hp⟩,
      Finset.mem_filter.mpr ⟨hnI, hp2n⟩⟩
  have hbad_card : (((Finset.Icc 1 N).filter (fun n ↦ ¬ Squarefree n)).card : ℝ) ≤
      (7 / 10 : ℝ) * (N : ℝ) := by
    calc (((Finset.Icc 1 N).filter (fun n ↦ ¬ Squarefree n)).card : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            (((Finset.Icc 1 N).filter (fun n ↦ p ^ 2 ∣ n)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (N : ℝ) / ((p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr := (Finset.mem_filter.mp hp).2
          refine (Nat.cast_le.mpr (card_filter_dvd_Icc_le N (p ^ 2) (Nat.pow_pos hp_pr.pos))).trans
            ((le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hp_pr.pos))).mpr ?_)
          exact_mod_cast Nat.div_mul_le_self N (p ^ 2)
      _ = (N : ℝ) * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 1 / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (7 / 10 : ℝ) * (N : ℝ) := by
          suffices ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 1 / ((p : ℝ) ^ 2) ≤ 7 / 10 by nlinarith
          have hsplit_p : (Finset.Icc 2 N).filter Nat.Prime ⊆
              ({2, 3} : Finset ℕ) ∪ Finset.Icc 4 N := fun p hp ↦ by
            obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
            by_cases hp3 : p ≤ 3
            · apply Finset.mem_union_left; have := hp_pr.two_le; interval_cases p <;> simp
            · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,
                (Finset.mem_Icc.mp hpI).2⟩)
          have hunion_le : ∑ p ∈ ({2, 3} : Finset ℕ) ∪ Finset.Icc 4 N, 1 / ((p : ℝ) ^ 2) ≤
              (∑ p ∈ ({2, 3} : Finset ℕ), 1 / ((p : ℝ) ^ 2)) +
                ∑ k ∈ Finset.Icc 4 N, 1 / ((k : ℝ) ^ 2) := by
            have := Finset.sum_union_inter (s₁ := ({2, 3} : Finset ℕ))
              (s₂ := Finset.Icc 4 N) (f := fun k ↦ 1 / ((k : ℝ) ^ 2))
            linarith [show (0 : ℝ) ≤ ∑ k ∈ ({2, 3} : Finset ℕ) ∩ Finset.Icc 4 N,
              1 / ((k : ℝ) ^ 2) from Finset.sum_nonneg fun _ _ ↦ by positivity]
          have htail : ∑ k ∈ Finset.Icc 4 N, 1 / ((k : ℝ) ^ 2) ≤ 1 / 3 := by
            refine (Finset.sum_le_sum (g := fun k : ℕ ↦ 1 / ((k : ℝ) * ((k : ℝ) - 1)))
              fun k hk ↦ ?_).trans ?_
            · have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
            · rw [sum_Icc_inv_mul_sub_one (by omega : 1 ≤ 3) (by omega : 3 ≤ N)]
              push_cast; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
          have hsmall : ∑ p ∈ ({2, 3} : Finset ℕ), 1 / ((p : ℝ) ^ 2) = 13 / 36 := by
            rw [Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsplit_p fun _ _ _ ↦ by positivity).trans
            (hunion_le.trans (by linarith))
  linarith [Nat.sub_one_lt_floor x]

private lemma sum_ge_one_eighth_of_defect_le {g : ArithmeticFunction ℝ}
    (hg : g.IsCompletelyMultiplicative) (hb : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1)
    {x : ℝ} (hx : 10 ≤ x)
    (hA : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ) ≤ 1 / 8) :
    x / 8 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n := by
  set N := ⌊x⌋₊
  set S_sq := (Finset.Icc 1 N).filter Squarefree
  have hsq_sub : S_sq ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have h1 : ∑ n ∈ S_sq, (1 - ∑ p ∈ n.primeFactors, (1 - g p)) ≤ ∑ n ∈ S_sq, g n := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [map_eq_prod_primeFactors_of_squarefree hg (Finset.mem_filter.mp hn).2]
    exact one_sub_sum_one_sub_le_prod fun p hp ↦ hb p (Nat.prime_of_mem_primeFactors hp)
  have h2 : ∑ n ∈ S_sq, ∑ p ∈ n.primeFactors, (1 - g p) ≤
      x * ∑ p ∈ Nat.primesLE N, (1 - g p) / (p : ℝ) := by
    calc ∑ n ∈ S_sq, ∑ p ∈ n.primeFactors, (1 - g p)
        ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors, (1 - g p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsq_sub fun n _ _ ↦
            Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr (hb p (Nat.prime_of_mem_primeFactors hp)).2
      _ = ∑ n ∈ Finset.Icc 1 N,
            ∑ p ∈ Nat.primesLE N, if p ∈ n.primeFactors then (1 - g p) else 0 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun ⟨hp, hpn, hn0⟩ ↦ ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans
            (Finset.mem_Icc.mp hn).2, hp⟩, hp, hpn, hn0⟩, fun ⟨_, h⟩ ↦ h⟩
      _ = ∑ p ∈ Nat.primesLE N,
            (1 - g p) * (((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).card : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_pr := (Nat.mem_primesLE.mp hp).2
          have hfilt : (Finset.Icc 1 N).filter (fun n ↦ p ∈ n.primeFactors) =
              (Finset.Icc 1 N).filter (fun n ↦ p ∣ n) := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
            exact ⟨fun ⟨hI, _, hpn, _⟩ ↦ ⟨hI, hpn⟩,
              fun ⟨⟨hn1, hnN⟩, hpn⟩ ↦ ⟨⟨hn1, hnN⟩, hp_pr, hpn, by omega⟩⟩
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Nat.primesLE N, (1 - g p) * (x / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr := (Nat.mem_primesLE.mp hp).2
          refine mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_filter_dvd_Icc_le N p
            hp_pr.pos)).trans ((le_div_iff₀ (Nat.cast_pos.mpr hp_pr.pos)).mpr ?_))
            (sub_nonneg.mpr (hb p hp_pr).2)
          rw [← Nat.cast_mul]
          exact (Nat.cast_le.mpr (Nat.div_mul_le_self N p)).trans (Nat.floor_le (by linarith))
      _ = x * ∑ p ∈ Nat.primesLE N, (1 - g p) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (S_sq.card : ℝ) - ∑ n ∈ S_sq, ∑ p ∈ n.primeFactors, (1 - g p) =
      ∑ n ∈ S_sq, (1 - ∑ p ∈ n.primeFactors, (1 - g p)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hsq_sub fun n hn _ ↦
    (apply_mem_Icc_of_isCompletelyMultiplicative hg hb (Finset.mem_Icc.mp hn).1).1
  nlinarith [card_filter_squarefree_ge_quarter hx]

private lemma sum_prime_log_mul_sum_le_log_mul_sum {g : ArithmeticFunction ℝ}
    (hg : g.IsCompletelyMultiplicative) (hb : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, g p * Real.log (p : ℝ) *
        (∑ k ∈ Finset.Icc 1 ⌊x / (p : ℝ)⌋₊, g k) ≤
      Real.log x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n := by
  set N := ⌊x⌋₊; have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc ∑ p ∈ Nat.primesLE N, g p * Real.log (p : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊x / (p : ℝ)⌋₊, g k)
      = ∑ p ∈ Nat.primesLE N, ∑ n ∈ (Finset.Icc 1 N).filter (p ∣ ·), g n * Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_pr := (Nat.mem_primesLE.mp hp).2
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
        have hbij : (Finset.Icc 1 ⌊x / (p : ℝ)⌋₊).image (p * ·) =
            (Finset.Icc 1 N).filter (p ∣ ·) := by
          ext n; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]; refine ⟨?_, ?_⟩
          · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
            have hpk_le : ((p * k : ℕ) : ℝ) ≤ x := by
              rw [Nat.cast_mul]; exact (le_div_iff₀' hp_pos).mp
                ((Nat.cast_le.mpr hkx).trans (Nat.floor_le (by positivity)))
            exact ⟨⟨Nat.mul_pos hp_pr.pos hk1, (Nat.le_floor_iff hx0.le).mpr hpk_le⟩,
              dvd_mul_right p k⟩
          · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp at hn1
            have hpk_x : (p : ℝ) * (k : ℝ) ≤ x := by
              exact_mod_cast (show ((p * k : ℕ) : ℝ) ≤ x from
                (Nat.cast_le.mpr hnN).trans (Nat.floor_le hx0.le))
            exact ⟨k, ⟨hk1, (Nat.le_floor_iff (by positivity)).mpr
              ((le_div_iff₀' hp_pos).mpr hpk_x)⟩, rfl⟩
        rw [← hbij, Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hp_pr.ne_zero hab),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [hg.map_mul]; ring
    _ = ∑ n ∈ Finset.Icc 1 N, g n * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
        have hexp : ∀ p ∈ Nat.primesLE N,
            (∑ n ∈ (Finset.Icc 1 N).filter (p ∣ ·), g n * Real.log (p : ℝ)) =
              ∑ n ∈ Finset.Icc 1 N, if p ∈ n.primeFactors then g n * Real.log (p : ℝ) else 0 := by
          intro p hp; have hp_pr := (Nat.mem_primesLE.mp hp).2
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
          exact ⟨fun ⟨⟨hn1, hnN⟩, hpn⟩ ↦ ⟨⟨hn1, hnN⟩, hp_pr, hpn, by omega⟩,
            fun ⟨hI, _, hpn, _⟩ ↦ ⟨hI, hpn⟩⟩
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [← Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hp, hpn, hn0⟩ ↦
          ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans (Finset.mem_Icc.mp hn).2, hp⟩,
            hp, hpn, hn0⟩⟩
    _ ≤ Real.log x * ∑ n ∈ Finset.Icc 1 N, g n := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        have hgn0 : 0 ≤ g n := (apply_mem_Icc_of_isCompletelyMultiplicative hg hb hn1).1
        have hlog_sum : ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ Real.log x := by
          rw [← Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr
            (Nat.prime_of_mem_primeFactors hp).ne_zero)]
          refine Real.log_le_log (Finset.prod_pos fun p hp ↦
            Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) ?_
          exact (Nat.cast_prod _ _).symm.trans_le
            ((Nat.cast_le.mpr (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n))).trans
              ((Nat.cast_le.mpr hnN).trans (Nat.floor_le hx0.le)))
        nlinarith

/-! ### Dyadic Prime Sums and Modular Inductive Sublemmas -/

private lemma exists_one_dyadic_prime_log_div_ge :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ t : ℝ, 2 * T₀ ≤ t →
      (1 / 4 : ℝ) ≤ ∑ p ∈ (Finset.Ioc ⌊t / 2⌋₊ ⌊t⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) := by
  obtain ⟨c, C, hc_pos, hC_pos, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set L : ℝ := max 1 (Real.log (8 * C + 1) / c); set T₀ : ℝ := max 4 (Real.exp (L ^ 2))
  have htheta_bounds : ∀ t : ℝ, T₀ ≤ t →
      (7 / 8 : ℝ) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (9 / 8 : ℝ) * t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [le_max_left 4 (Real.exp (L ^ 2))]
    have hL2 : L ^ 2 ≤ Real.log t := by
      simpa using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht)
    have hsqrt : L ≤ Real.sqrt (Real.log t) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ L)]; exact Real.sqrt_le_sqrt hL2
    have hlogC : Real.log (8 * C + 1) ≤ c * Real.sqrt (Real.log t) :=
      ((mul_comm c L ▸ (div_le_iff₀ hc_pos).mp (le_max_right 1 _)) :
        Real.log (8 * C + 1) ≤ c * L).trans (mul_le_mul_of_nonneg_left hsqrt hc_pos.le)
    have hexp_le : C * Real.exp (-c * Real.sqrt (Real.log t)) ≤ 1 / 8 := by
      rw [show -c * Real.sqrt (Real.log t) = -(c * Real.sqrt (Real.log t)) by ring,
        Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith [show 8 * C + 1 ≤ Real.exp (c * Real.sqrt (Real.log t)) by
        simpa [Real.exp_log (by positivity : 0 < 8 * C + 1)] using Real.exp_le_exp.mpr hlogC]
    have habs := htheta t (by linarith [le_max_left 4 (Real.exp (L ^ 2))])
    have herr : C * t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ t / 8 :=
      (by ring : C * t * Real.exp (-c * Real.sqrt (Real.log t)) =
        t * (C * Real.exp (-c * Real.sqrt (Real.log t)))).trans_le
        ((mul_le_mul_of_nonneg_left hexp_le ht_pos.le).trans_eq (by ring))
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  refine ⟨T₀, le_max_left _ _, fun t ht ↦ ?_⟩
  have hT₀4 : 4 ≤ T₀ := le_max_left _ _; have ht_pos : 0 < t := by linarith
  obtain ⟨hlo, _⟩ := htheta_bounds t (by linarith)
  obtain ⟨_, hhi⟩ := htheta_bounds (t / 2) (by linarith)
  have hsub_sum : Chebyshev.theta t - Chebyshev.theta (t / 2) =
      ∑ p ∈ (Finset.Ioc ⌊t / 2⌋₊ ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    have hsub_set : (Finset.Icc 0 ⌊t / 2⌋₊).filter Nat.Prime ⊆
        (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.floor_mono (by linarith))⟩,
        (Finset.mem_filter.mp hp).2⟩
    rw [← Finset.sum_sdiff hsub_set]
    have hsdiff : (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime \
        (Finset.Icc 0 ⌊t / 2⌋₊).filter Nat.Prime =
        (Finset.Ioc ⌊t / 2⌋₊ ⌊t⌋₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      by_cases hp : p.Prime <;> [ (simp [hp]; omega); simp [hp] ]
    rw [hsdiff]; ring
  have hdiv_ge : (1 / t) * (∑ p ∈ (Finset.Ioc ⌊t / 2⌋₊ ⌊t⌋₊).filter Nat.Prime,
      Real.log (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc ⌊t / 2⌋₊ ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp; rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_lt.le))
      (Nat.cast_pos.mpr hp_pr.pos) ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2).trans
        (Nat.floor_le ht_pos.le))
  have h516 : (1 / 4 : ℝ) ≤ (1 / t) * ((5 / 16 : ℝ) * t) := by field_simp [ht_pos.ne']; norm_num
  exact h516.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hdiv_ge)

private noncomputable abbrev dyadicPrimeBound (T₀ : ℝ) : Prop :=
  ∀ x y : ℝ, 2 ≤ y → 2 * T₀ ≤ x / y → Real.log y / 8 ≤
    ∑ p ∈ (Finset.Ioc ⌊x / y⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private abbrev primeBounded01 (g : ArithmeticFunction ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1

private lemma exists_dyadic_sum_prime_log_div_ge : ∃ T₀ : ℝ, 4 ≤ T₀ ∧ dyadicPrimeBound T₀ := by
  obtain ⟨T₀, hT₀_ge4, hdyadic_one⟩ := exists_one_dyadic_prime_log_div_ge
  refine ⟨T₀, hT₀_ge4, fun x y hy2 hxy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hx_pos : 0 < x := (div_pos_iff_of_pos_right hy_pos).mp (by linarith)
  set k : ℕ := Nat.log 2 ⌊y⌋₊
  have hfy2 : 2 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy_pos.le).mpr hy2
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hpow_le_y : ((2 ^ k : ℕ) : ℝ) ≤ y :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le hy_pos.le)
  have hlogy_le : Real.log y ≤ 2 * (k : ℝ) := by
    have hy_lt_pow : y < ((2 ^ (k + 1) : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one y).trans_le
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊y⌋₊)
    have h1 := Real.log_le_log hy_pos hy_lt_pow.le
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1; push_cast at h1
    nlinarith [Real.log_two_lt_d9, (Nat.one_le_cast.mpr hk1 : (1 : ℝ) ≤ k)]
  let B_j : ℕ → Finset ℕ := fun j ↦
    (Finset.Ioc ⌊x / (2 : ℝ) ^ (j + 1)⌋₊ ⌊x / (2 : ℝ) ^ j⌋₊).filter Nat.Prime
  have htel : ∀ m ≤ k, (m : ℝ) * (1 / 4 : ℝ) ≤
      ∑ p ∈ (Finset.Ioc ⌊x / (2 : ℝ) ^ m⌋₊ ⌊x⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hpow_m1 : (2 : ℝ) ^ (m + 1) ≤ y :=
        (pow_le_pow_right₀ one_le_two hm).trans ((by push_cast; rfl : (2 : ℝ) ^ k = _).trans_le
          hpow_le_y)
      have htm_ge : 2 * T₀ ≤ x / (2 : ℝ) ^ m := by
        have hxy_le := div_le_div_of_nonneg_left hx_pos.le (by positivity) hpow_m1
        rw [pow_succ, div_mul_eq_div_div] at hxy_le; linarith
      have hstep := hdyadic_one (x / (2 : ℝ) ^ m) htm_ge
      rw [show (x / (2 : ℝ) ^ m) / 2 = x / (2 : ℝ) ^ (m + 1) by rw [pow_succ]; ring] at hstep
      have hdisj : Disjoint
          ((Finset.Ioc ⌊x / (2 : ℝ) ^ m⌋₊ ⌊x⌋₊).filter Nat.Prime) (B_j m) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2; omega
      have hunion : (Finset.Ioc ⌊x / (2 : ℝ) ^ m⌋₊ ⌊x⌋₊).filter Nat.Prime ∪ B_j m ⊆
          (Finset.Ioc ⌊x / (2 : ℝ) ^ (m + 1)⌋₊ ⌊x⌋₊).filter Nat.Prime := fun p hp ↦ by
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt
            (Nat.floor_mono (div_le_div_of_nonneg_left hx_pos.le (by positivity)
              (pow_le_pow_right₀ one_le_two (Nat.le_succ m))))
            (Finset.mem_Ioc.mp hpI).1, (Finset.mem_Ioc.mp hpI).2⟩, hp_pr⟩
        · obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hpI).1,
            (Finset.mem_Ioc.mp hpI).2.trans (Nat.floor_mono
              (_root_.div_le_self hx_pos.le (one_le_pow₀ one_le_two)))⟩, hp_pr⟩
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hunion
        (f := fun (p : ℕ) ↦ Real.log (p : ℝ) / (p : ℝ)) fun p hp _ ↦ div_nonneg
          (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.one_lt.le))
          (Nat.cast_nonneg p)
      rw [Finset.sum_union hdisj] at hsum_ge
      have hih := ih (Nat.le_of_succ_le hm); push_cast; linarith
  have hk_sum := htel k le_rfl
  have hsub_final : (Finset.Ioc ⌊x / (2 : ℝ) ^ k⌋₊ ⌊x⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc ⌊x / y⌋₊ ⌊x⌋₊).filter Nat.Prime := fun p hp ↦ by
    obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
    have hfl : ⌊x / y⌋₊ ≤ ⌊x / (2 : ℝ) ^ k⌋₊ := Nat.floor_mono
      (div_le_div_of_nonneg_left hx_pos.le (by positivity) (by simpa using hpow_le_y))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hpI).1, (Finset.mem_Ioc.mp hpI).2⟩, hp_pr⟩
  have hle_final := Finset.sum_le_sum_of_subset_of_nonneg hsub_final
    (f := fun (p : ℕ) ↦ Real.log (p : ℝ) / (p : ℝ)) fun p hp _ ↦ div_nonneg
      (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.one_lt.le))
      (Nat.cast_nonneg p)
  linarith

private lemma one_sub_exp_neg_ge_half_min {d : ℝ} (hd : 0 ≤ d) :
    (1 / 2 : ℝ) * min d 1 ≤ 1 - Real.exp (-d) := by
  have hexp : Real.exp (-d) ≤ (1 + d)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp d])
  have hrat : (1 / 2 : ℝ) * min d 1 ≤ 1 - (1 + d)⁻¹ := by
    rw [show 1 - (1 + d)⁻¹ = d / (1 + d) by field_simp [show (1 + d : ℝ) ≠ 0 by linarith]; ring]
    by_cases hd1 : d ≤ 1 <;>
      [ (rw [min_eq_left hd1, le_div_iff₀ (by linarith)]; nlinarith);
        (rw [min_eq_right (le_of_not_ge hd1), le_div_iff₀ (by linarith)]; linarith) ]
  linarith

private lemma exp_sub_one_ge_quarter_sq {t : ℝ} (ht : 0 ≤ t) :
    t + t ^ 2 / 4 ≤ Real.exp t - 1 := by
  have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h2 : (1 + t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (Real.exp (t / 2)) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
  nlinarith

private lemma primesLE_sdiff_eq_Ioc_filter (a b : ℕ) :
    Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
  ext p; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  by_cases hp : p.Prime <;> [ (simp [hp]; omega); simp [hp] ]

private lemma sum_Ioc_prime_inv_ge_log_div_sub {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log b / Real.log a) - 30 / Real.log a ≤
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
  have hb : 2 ≤ b := ha.trans hab
  have hla : 0 < Real.log a := Real.log_pos (one_lt_two.trans_le ha)
  have hlb : 0 < Real.log b := Real.log_pos (one_lt_two.trans_le hb)
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := fun _ hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hab),
      (Nat.mem_primesLE.mp hp).2⟩
  have hm_eq : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) =
      EulerProduct.mertensSecondSum b - EulerProduct.mertensSecondSum a := by
    rw [EulerProduct.mertensSecondSum_eq b, EulerProduct.mertensSecondSum_eq a,
      ← Finset.sum_sdiff hsub, primesLE_sdiff_eq_Ioc_filter]; ring
  rw [hm_eq, Real.log_div hlb.ne' hla.ne']
  have h1 := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hb)).1
  have h2 := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le ha)).2
  have hdiv : 15 / Real.log b ≤ 15 / Real.log a :=
    div_le_div_of_nonneg_left (by norm_num) hla (Real.log_le_log (by linarith) hab)
  linarith [show 30 / Real.log a = 15 / Real.log a + 15 / Real.log a by ring]

private noncomputable def defectSum (g : ArithmeticFunction ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊t⌋₊, (1 - g p) / (p : ℝ)

private noncomputable abbrev defectScale (g : ArithmeticFunction ℝ) (t : ℝ) : ℝ :=
  Real.exp (defectSum g t)

private noncomputable abbrev topScale (g : ArithmeticFunction ℝ) (t : ℝ) : ℝ :=
  t ^ (1 / (8 * defectScale g t))

private noncomputable abbrev primeLogMassIoc (g : ArithmeticFunction ℝ) (s t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊t⌋₊).filter Nat.Prime, g p * (Real.log (p : ℝ) / (p : ℝ))

private noncomputable abbrev defectPenalty (M₀ : ℝ) (g : ArithmeticFunction ℝ) (t : ℝ) : ℝ :=
  M₀ * defectScale g t * Real.log (2 * defectScale g t)

private lemma defectSum_nonneg {g : ArithmeticFunction ℝ} (hb : primeBounded01 g) (t : ℝ) :
    0 ≤ defectSum g t :=
  Finset.sum_nonneg fun p hp ↦
    div_nonneg (sub_nonneg.mpr (hb p (Nat.mem_primesLE.mp hp).2).2) (Nat.cast_nonneg p)

private lemma defectSum_mono {g : ArithmeticFunction ℝ} (hb : primeBounded01 g) :
    Monotone (defectSum g) := fun _ _ hst ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp ↦ Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hst),
      (Nat.mem_primesLE.mp hp).2⟩)
    (fun p hp _ ↦ div_nonneg (sub_nonneg.mpr (hb p (Nat.mem_primesLE.mp hp).2).2)
      (Nat.cast_nonneg p))

private lemma defectSum_sub_eq_sum_Ioc (g : ArithmeticFunction ℝ) {s t : ℝ} (hst : s ≤ t) :
    defectSum g t - defectSum g s =
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊t⌋₊).filter Nat.Prime, (1 - g p) / (p : ℝ) := by
  dsimp [defectSum]
  have hsub : Nat.primesLE ⌊s⌋₊ ⊆ Nat.primesLE ⌊t⌋₊ := fun _ hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hst),
      (Nat.mem_primesLE.mp hp).2⟩
  rw [← Finset.sum_sdiff hsub, primesLE_sdiff_eq_Ioc_filter]; ring

private lemma sum_Ioc_one_sub_mul_log_div_le {g : ArithmeticFunction ℝ} (hb : primeBounded01 g)
    {s t : ℝ} (ht0 : 0 < t) (hst : s ≤ t) :
    ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊t⌋₊).filter Nat.Prime, (1 - g p) * (Real.log (p : ℝ) / (p : ℝ)) ≤
      Real.log t * (defectSum g t - defectSum g s) := by
  rw [defectSum_sub_eq_sum_Ioc g hst, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
  obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
  have hpt : (p : ℝ) ≤ t := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2).trans (Nat.floor_le ht0.le)
  exact (by ring : (1 - g p) * (Real.log (p : ℝ) / (p : ℝ)) =
    Real.log (p : ℝ) * ((1 - g p) / (p : ℝ))).trans_le
    (mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) hpt)
      (div_nonneg (sub_nonneg.mpr (hb p hp_pr).2) (Nat.cast_nonneg p)))

private lemma sum_Ioc_log_div_split (g : ArithmeticFunction ℝ) (a b : ℕ) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, g p * (Real.log (p : ℝ) / (p : ℝ))) +
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - g p) * (Real.log (p : ℝ) / (p : ℝ)) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mass_above_rpow_ge {g : ArithmeticFunction ℝ} (hb : primeBounded01 g)
    {t : ℝ} (ht1 : 1 ≤ t) (hlog_z : 60 < Real.log t / (8 * defectScale g t)) :
    Real.log t / (8 * defectScale g t) ≤ primeLogMassIoc g (topScale g t) t := by
  set ut := defectScale g t; set z := topScale g t
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hut1 : 1 ≤ ut := Real.one_le_exp (defectSum_nonneg hb t)
  have hlogt_pos : 0 < Real.log t :=
    (div_pos_iff_of_pos_right (by positivity)).mp (by linarith : 0 < Real.log t / (8 * ut))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos ht0 _
  have hlogz_eq : Real.log z = Real.log t / (8 * ut) := by
    dsimp [z, topScale]; rw [Real.log_rpow ht0]; ring
  have hz2 : 2 ≤ z := by
    have hexp2 : Real.exp 2 ≤ z := by
      rw [← Real.exp_log hz_pos]; exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hzt : z ≤ t := by
    conv_rhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (div_le_one_of_le₀ (by linarith) (by positivity))
  set P_z := (Finset.Ioc ⌊z⌋₊ ⌊t⌋₊).filter Nat.Prime
  by_contra hlt; push Not at hlt
  have hg_inv_le : ∑ p ∈ P_z, g p / (p : ℝ) ≤ 1 := by
    have h1 : ∑ p ∈ P_z, g p / (p : ℝ) ≤ (1 / Real.log z) * primeLogMassIoc g z t := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
      have hlog_lt := Real.log_lt_log hz_pos ((Nat.floor_lt hz_pos.le).mp (Finset.mem_Ioc.mp hpI).1)
      rw [show (1 / Real.log z) * (g p * (Real.log (p : ℝ) / (p : ℝ))) =
        (g p / (p : ℝ)) * (Real.log (p : ℝ) / Real.log z) by ring]
      exact le_mul_of_one_le_right (div_nonneg (hb p hp_pr).1 (Nat.cast_nonneg p))
        ((one_le_div (by linarith)).mpr hlog_lt.le)
    rw [hlogz_eq] at h1
    have hpos_r : 0 < Real.log t / (8 * ut) := by linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans_eq
      (one_div_mul_cancel hpos_r.ne'))
  have hm := sum_Ioc_prime_inv_ge_log_div_sub hz2 hzt
  rw [show Real.log t / Real.log z = 8 * ut by
    rw [hlogz_eq]; field_simp [hlogt_pos.ne', show (8 * ut : ℝ) ≠ 0 by positivity]] at hm
  have hPz_sub : P_z ⊆ Nat.primesLE ⌊t⌋₊ := fun _ hp ↦
    Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2,
      (Finset.mem_filter.mp hp).2⟩
  have hA_ge : ∑ p ∈ P_z, (1 - g p) / (p : ℝ) ≤ defectSum g t :=
    Finset.sum_le_sum_of_subset_of_nonneg hPz_sub fun p hp _ ↦
      div_nonneg (sub_nonneg.mpr (hb p (Nat.mem_primesLE.mp hp).2).2) (Nat.cast_nonneg p)
  have hsplit_Pz : ∑ p ∈ P_z, (1 - g p) / (p : ℝ) =
      (∑ p ∈ P_z, 1 / (p : ℝ)) - ∑ p ∈ P_z, g p / (p : ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlog8u : Real.log (8 * ut) = Real.log 8 + defectSum g t := by
    dsimp [ut, defectScale]
    rw [Real.log_mul (by norm_num) (Real.exp_pos (defectSum g t)).ne', Real.log_exp]
  have hlog8_gt : (2 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9]
  have h30_lt : 30 / Real.log z < 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

private lemma phi_diff_lower {M₀ : ℝ} (hM₀ : 64000 ≤ M₀) {g : ArithmeticFunction ℝ}
    (hb : primeBounded01 g) {s t : ℝ} (hst : s ≤ t) :
    (M₀ / 2) * defectScale g t * min (defectSum g t - defectSum g s) 1 *
        Real.log (2 * defectScale g t) ≤
      defectPenalty M₀ g t - defectPenalty M₀ g s := by
  set ut := defectScale g t; set us := defectScale g s
  have hM₀_pos : 0 < M₀ := by linarith
  have hAs_le : defectSum g s ≤ defectSum g t := defectSum_mono hb hst
  have hut1 : 1 ≤ ut := Real.one_le_exp (defectSum_nonneg hb t)
  have hlog2ut_nn : 0 ≤ Real.log (2 * ut) := Real.log_nonneg (by linarith)
  have hlog_mono : Real.log (2 * us) ≤ Real.log (2 * ut) :=
    Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr hAs_le])
  have h1 : M₀ * (ut - us) * Real.log (2 * ut) ≤ M₀ * ut * Real.log (2 * ut) -
      M₀ * us * Real.log (2 * us) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_mono (by positivity : (0 : ℝ) ≤ us)]
  have hut_diff : ut - us = ut * (1 - Real.exp (-(defectSum g t - defectSum g s))) := by
    dsimp [ut, us, defectScale]; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [hut_diff] at h1
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_sub_exp_neg_ge_half_min (sub_nonneg.mpr hAs_le))
      (mul_nonneg hM₀_pos.le (by positivity : (0 : ℝ) ≤ ut))) hlog2ut_nn
  exact (by linarith : (M₀ / 2) * ut * _ * _ ≤ M₀ * (ut * _) * _).trans h1

private lemma inductive_step_large_defect {M₀ : ℝ} (hM₀ : 64000 ≤ M₀)
    {g : ArithmeticFunction ℝ} (hb : primeBounded01 g) {t : ℝ} (ht1 : 1 ≤ t)
    (hlog_z : 60 < Real.log t / (8 * defectScale g t))
    (hsub1 : 1 / (1000 * defectScale g t) ≤ defectSum g t - defectSum g (t / topScale g t)) :
    Real.log t ≤ ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ)) *
      Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) := by
  set ut := defectScale g t; set z : ℝ := topScale g t
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hut1 : 1 ≤ ut := Real.one_le_exp (defectSum_nonneg hb t)
  have hlog2ut : (1 / 2 : ℝ) < Real.log (2 * ut) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos (by linarith))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos ht0 _
  set P_z := (Finset.Ioc ⌊z⌋₊ ⌊t⌋₊).filter Nat.Prime
  have hPz_sub : P_z ⊆ Nat.primesLE ⌊t⌋₊ := fun _ hp ↦
    Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2,
      (Finset.mem_filter.mp hp).2⟩
  calc Real.log t
      ≤ 16 * ut * primeLogMassIoc g z t := by
        have hm := mul_le_mul_of_nonneg_left (mass_above_rpow_ge hb ht1 hlog_z)
          (by positivity : (0 : ℝ) ≤ 16 * ut)
        have heq : 16 * ut * (Real.log t / (8 * ut)) = 2 * Real.log t := by
          field_simp [show (ut : ℝ) ≠ 0 by positivity]; ring
        have hlt_pos : 0 < Real.log t :=
          (div_pos_iff_of_pos_right (by positivity)).mp (by linarith : 0 < Real.log t / (8 * ut))
        linarith
    _ = ∑ p ∈ P_z, g p * (Real.log (p : ℝ) / (p : ℝ)) * (16 * ut) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ p ∈ P_z, g p * (Real.log (p : ℝ) / (p : ℝ)) *
          Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
        have hpz : z < (p : ℝ) := (Nat.floor_lt hz_pos.le).mp (Finset.mem_Ioc.mp hpI).1
        have hmin_ge : 1 / (1000 * ut) ≤ min (defectSum g t - defectSum g (t / (p : ℝ))) 1 :=
          le_min (hsub1.trans (sub_le_sub_left (defectSum_mono hb
            (div_le_div_of_nonneg_left ht0.le hz_pos hpz.le)) _))
            (div_le_one_of_le₀ (by linarith) (by positivity))
        have hphi_p := phi_diff_lower hM₀ hb
          (_root_.div_le_self ht0.le (Nat.one_le_cast.mpr hp_pr.one_lt.le))
        have hphi_4 : 4 * Real.log (2 * ut) ≤
            defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ)) := by
          have hbase : (32 : ℝ) ≤ (M₀ / 2) * ut * (1 / (1000 * ut)) := by
            rw [show (M₀ / 2) * ut * (1 / (1000 * ut)) = (M₀ / 2000) * (ut / ut) by ring,
              div_self (by positivity)]; linarith
          have h32 := mul_le_mul_of_nonneg_right
            (hbase.trans (mul_le_mul_of_nonneg_left hmin_ge
              (by positivity : (0 : ℝ) ≤ (M₀ / 2) * ut)))
            (by linarith : (0 : ℝ) ≤ Real.log (2 * ut))
          linarith
        have hexp_16u : 16 * ut ≤
            Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) := by
          have hpow : (2 * ut) ^ (4 : ℕ) ≤
              Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 * ut) ^ (4 : ℕ)), Real.log_pow]
            push_cast; exact Real.exp_le_exp.mpr hphi_4
          exact (by nlinarith [le_self_pow₀ hut1 (by omega : 4 ≠ 0)] :
            16 * ut ≤ (2 * ut) ^ (4 : ℕ)).trans hpow
        exact mul_le_mul_of_nonneg_left hexp_16u (mul_nonneg (hb p hp_pr).1
          (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_lt.le)) (Nat.cast_nonneg p)))
    _ ≤ ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ)) *
          Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hPz_sub fun p hp _ ↦
          mul_nonneg (mul_nonneg (hb p (Nat.mem_primesLE.mp hp).2).1
            (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_lt.le))
              (Nat.cast_nonneg p)))
            (Real.exp_pos (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ)))).le

private lemma fubini_defect_sum (g : ArithmeticFunction ℝ) {t : ℝ} (ht0 : 0 < t) :
    ∑ p ∈ Nat.primesLE ⌊t⌋₊,
        g p * (Real.log (p : ℝ) / (p : ℝ)) * (defectSum g t - defectSum g (t / (p : ℝ))) =
      ∑ q ∈ Nat.primesLE ⌊t⌋₊, ((1 - g q) / (q : ℝ)) * primeLogMassIoc g (t / (q : ℝ)) t := by
  calc ∑ p ∈ Nat.primesLE ⌊t⌋₊,
          g p * (Real.log (p : ℝ) / (p : ℝ)) * (defectSum g t - defectSum g (t / (p : ℝ)))
      = ∑ p ∈ Nat.primesLE ⌊t⌋₊, ∑ q ∈ Nat.primesLE ⌊t⌋₊,
          if t < (p : ℝ) * (q : ℝ) then
            g p * (Real.log (p : ℝ) / (p : ℝ)) * ((1 - g q) / (q : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_pr := (Nat.mem_primesLE.mp hp).2
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
        rw [defectSum_sub_eq_sum_Ioc g (_root_.div_le_self ht0.le
          (Nat.one_le_cast.mpr hp_pr.one_lt.le)), Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext q; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc]
        by_cases hq : q.Prime
        · simp only [hq, and_true]; rw [Nat.floor_lt (by positivity), div_lt_iff₀' hp_pos, and_comm]
        · simp [hq]
    _ = ∑ q ∈ Nat.primesLE ⌊t⌋₊, ((1 - g q) / (q : ℝ)) * primeLogMassIoc g (t / (q : ℝ)) t := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hq).2.pos
        rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ by ring
        ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc]
        by_cases hp : p.Prime
        · simp only [hp, and_true]
          rw [Nat.floor_lt (by positivity), div_lt_iff₀' hq_pos, mul_comm (q : ℝ), and_comm]
        · simp [hp]

private lemma iq_ge_of_gt_floor {T₀ : ℝ} (hdyadic : dyadicPrimeBound T₀)
    {g : ArithmeticFunction ℝ} (hb : primeBounded01 g) {t : ℝ} (ht1 : 1 ≤ t)
    (hlog_z_gt : 60 < Real.log (topScale g t)) (htz_gt_2T0 : 2 * T₀ < t / topScale g t)
    (hsub2 : defectSum g t - defectSum g (t / topScale g t) < 1 / (1000 * defectScale g t))
    {q : ℕ} (hq : q ∈ Nat.primesLE ⌊t⌋₊) (hqz10 : ⌊(topScale g t) ^ (1 / 10 : ℝ)⌋₊ < q) :
    Real.log (q : ℝ) / (80 * defectScale g t) ≤ primeLogMassIoc g (t / (q : ℝ)) t := by
  set ut := defectScale g t; set z : ℝ := topScale g t; set z10 : ℝ := z ^ (1 / 10 : ℝ)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hut1 : 1 ≤ ut := Real.one_le_exp (defectSum_nonneg hb t)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos ht0 _
  have hlog_z : Real.log z = Real.log t / (8 * ut) := by
    dsimp [z, topScale]; rw [Real.log_rpow ht0]; ring
  have hlogt_pos : 0 < Real.log t :=
    (div_pos_iff_of_pos_right (by positivity)).mp (by linarith : 0 < Real.log t / (8 * ut))
  have hz2 : 2 ≤ z := by
    have hexp2 : Real.exp 2 ≤ z := by
      rw [← Real.exp_log hz_pos]; exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]
  obtain ⟨hqN, hq_pr⟩ := Nat.mem_primesLE.mp hq
  have hqt : (q : ℝ) ≤ t := (Nat.cast_le.mpr hqN).trans (Nat.floor_le ht0.le)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pr.pos
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq_pr.one_lt.le)
  by_cases hqz : z ≤ (q : ℝ)
  · have hdy_z := hdyadic t z hz2 htz_gt_2T0.le
    rw [hlog_z, sum_Ioc_log_div_split g] at hdy_z
    have hdef_z : ∑ p ∈ (Finset.Ioc ⌊t / z⌋₊ ⌊t⌋₊).filter Nat.Prime,
          (1 - g p) * (Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log t / (1000 * ut) :=
      (sum_Ioc_one_sub_mul_log_div_le hb ht0 (_root_.div_le_self ht0.le (by linarith))).trans
        ((mul_le_mul_of_nonneg_left hsub2.le hlogt_pos.le).trans_eq (by ring))
    have h64 : Real.log t / (80 * ut) ≤
        (Real.log t / (8 * ut)) / 8 - Real.log t / (1000 * ut) := by
      rw [div_div, show 8 * ut * 8 = 64 * ut by ring]
      have hm := mul_le_mul_of_nonneg_right (by norm_num : (1 / 80 : ℝ) ≤ 1 / 64 - 1 / 1000)
        (div_nonneg hlogt_pos.le (by positivity : (0 : ℝ) ≤ ut))
      linarith [show (1 / 80 : ℝ) * (Real.log t / ut) = Real.log t / (80 * ut) by ring,
        show (1 / 64 - 1 / 1000 : ℝ) * (Real.log t / ut) =
          Real.log t / (64 * ut) - Real.log t / (1000 * ut) by ring]
    have hIq_tz : Real.log t / (80 * ut) ≤ primeLogMassIoc g (t / z) t := by linarith
    have hsub_I : (Finset.Ioc ⌊t / z⌋₊ ⌊t⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc ⌊t / (q : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime := fun _ hp ↦ by
      obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨lt_of_le_of_lt (Nat.floor_mono (div_le_div_of_nonneg_left ht0.le hz_pos hqz))
          (Finset.mem_Ioc.mp hpI).1, (Finset.mem_Ioc.mp hpI).2⟩, hp_pr⟩
    exact (div_le_div_of_nonneg_right (Real.log_le_log hq_pos hqt) (by positivity)).trans
      (hIq_tz.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_I fun p hp _ ↦
        mul_nonneg (hb p (Finset.mem_filter.mp hp).2).1
          (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.one_lt.le))
            (Nat.cast_nonneg p))))
  · push Not at hqz
    have hqz10_r : z10 < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hqz10
    have htq_ge : t / z ≤ t / (q : ℝ) := div_le_div_of_nonneg_left ht0.le hq_pos hqz.le
    have hdy_q := hdyadic t q (Nat.ofNat_le_cast.mpr hq_pr.two_le) (htz_gt_2T0.le.trans htq_ge)
    rw [sum_Ioc_log_div_split g] at hdy_q
    have hdef_q : ∑ p ∈ (Finset.Ioc ⌊t / (q : ℝ)⌋₊ ⌊t⌋₊).filter Nat.Prime,
          (1 - g p) * (Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log t / (1000 * ut) :=
      (sum_Ioc_one_sub_mul_log_div_le hb ht0
        (_root_.div_le_self ht0.le (Nat.one_le_cast.mpr hq_pr.one_lt.le))).trans
        ((mul_le_mul_of_nonneg_left
          ((sub_le_sub_left (defectSum_mono hb htq_ge) _).trans hsub2.le) hlogt_pos.le).trans_eq
          (by ring))
    have hlogq_gt : Real.log t / (80 * ut) < Real.log (q : ℝ) := by
      have h := Real.log_lt_log (by positivity) hqz10_r
      rw [show Real.log z10 = Real.log z / 10 by dsimp [z10]; rw [Real.log_rpow hz_pos]; ring,
        hlog_z] at h
      linarith [show (Real.log t / (8 * ut)) / 10 = Real.log t / (80 * ut) by ring]
    have h80u : Real.log (q : ℝ) / (80 * ut) ≤ Real.log (q : ℝ) / 80 :=
      div_le_div_of_nonneg_left hlogq_nn (by positivity) (by linarith)
    have hdef_q' : Real.log t / (1000 * ut) ≤ (2 / 25 : ℝ) * Real.log (q : ℝ) := by
      linarith [show Real.log t / (1000 * ut) = (2 / 25 : ℝ) * (Real.log t / (80 * ut)) by ring]
    linarith

private lemma beat_W_of_bad_nonempty {T₀ : ℝ} (hdyadic : dyadicPrimeBound T₀)
    {g : ArithmeticFunction ℝ} (hb : primeBounded01 g) {t : ℝ} (ht1 : 1 ≤ t)
    (hlog_z_gt : 60 < Real.log (topScale g t)) (htz_gt_2T0 : 2 * T₀ < t / topScale g t)
    (hz10_lt_z : (topScale g t) ^ (1 / 10 : ℝ) < topScale g t)
    (hsub2 : defectSum g t - defectSum g (t / topScale g t) < 1 / (1000 * defectScale g t))
    (hB_nonempty : ((Nat.primesLE ⌊(topScale g t) ^ (1 / 10 : ℝ)⌋₊).filter
      (fun (q : ℕ) ↦ primeLogMassIoc g (t / (q : ℝ)) t < Real.log (q : ℝ) / 16)).Nonempty) :
    (∑ q ∈ Nat.primesLE ⌊t⌋₊, (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) + 7 ≤
      16000 * defectScale g t * ∑ p ∈ Nat.primesLE ⌊t⌋₊,
        g p * (Real.log (p : ℝ) / (p : ℝ)) * (defectSum g t - defectSum g (t / (p : ℝ))) := by
  set ut := defectScale g t; set z : ℝ := topScale g t; set z10 : ℝ := z ^ (1 / 10 : ℝ)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hut1 : 1 ≤ ut := Real.one_le_exp (defectSum_nonneg hb t)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos ht0 _
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_z : Real.log z = Real.log t / (8 * ut) := by
    dsimp [z, topScale]; rw [Real.log_rpow ht0]; ring
  have hlogt_pos : 0 < Real.log t :=
    (div_pos_iff_of_pos_right (by positivity)).mp (by linarith : 0 < Real.log t / (8 * ut))
  set B_bad := (Nat.primesLE ⌊z10⌋₊).filter
    (fun (q : ℕ) ↦ primeLogMassIoc g (t / (q : ℝ)) t < Real.log (q : ℝ) / 16)
  set q_star := B_bad.max' hB_nonempty
  obtain ⟨hqs_prLE, hqs_bad⟩ := Finset.mem_filter.mp (Finset.max'_mem B_bad hB_nonempty)
  obtain ⟨hqs_le_z10, hqs_pr⟩ := Nat.mem_primesLE.mp hqs_prLE
  have hqs2 : (2 : ℝ) ≤ q_star := Nat.ofNat_le_cast.mpr hqs_pr.two_le
  have hqs_lt_z : (q_star : ℝ) < z :=
    ((Nat.cast_le.mpr hqs_le_z10).trans (Nat.floor_le (by positivity))).trans_lt hz10_lt_z
  have hdy_qs := hdyadic t q_star hqs2
    (htz_gt_2T0.le.trans (div_le_div_of_nonneg_left ht0.le (Nat.cast_pos.mpr hqs_pr.pos)
      hqs_lt_z.le))
  rw [sum_Ioc_log_div_split g] at hdy_qs
  have hdef_qs : Real.log (q_star : ℝ) / (16 * Real.log t) ≤
      defectSum g t - defectSum g (t / (q_star : ℝ)) := by
    have hup := sum_Ioc_one_sub_mul_log_div_le hb ht0
      (_root_.div_le_self ht0.le (Nat.one_le_cast.mpr hqs_pr.one_lt.le))
    rw [div_le_iff₀ (by positivity)]
    linarith [show (defectSum g t - defectSum g (t / (q_star : ℝ))) * (16 * Real.log t) =
      16 * (Real.log t * (defectSum g t - defectSum g (t / (q_star : ℝ)))) by ring]
  set P_z := (Finset.Ioc ⌊z⌋₊ ⌊t⌋₊).filter Nat.Prime
  have hPz_sub : P_z ⊆ Nat.primesLE ⌊t⌋₊ := fun _ hp ↦
    Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2,
      (Finset.mem_filter.mp hp).2⟩
  have hmass_z := mass_above_rpow_ge hb ht1 (by linarith [hlog_z_gt, hlog_z])
  have hhalf1 : (∑ q ∈ Nat.primesLE q_star,
        (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) + 7 ≤
      8000 * ut * ∑ p ∈ Nat.primesLE ⌊t⌋₊,
        g p * (Real.log (p : ℝ) / (p : ℝ)) * (defectSum g t - defectSum g (t / (p : ℝ))) := by
    have hsum_ge : (Real.log (q_star : ℝ) / (16 * Real.log t)) * primeLogMassIoc g z t ≤
        ∑ p ∈ P_z, g p * (Real.log (p : ℝ) / (p : ℝ)) *
          (defectSum g t - defectSum g (t / (p : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
      have hpz : z < (p : ℝ) := (Nat.floor_lt hz_pos.le).mp (Finset.mem_Ioc.mp hpI).1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (hdef_qs.trans (sub_le_sub_left (defectSum_mono hb
          (div_le_div_of_nonneg_left ht0.le (Nat.cast_pos.mpr hqs_pr.pos)
            (hqs_lt_z.trans hpz).le)) _))
        (mul_nonneg (hb p hp_pr).1
          (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_lt.le)) (Nat.cast_nonneg p)))
    have hm := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hmass_z
        (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))).trans hsum_ge)
      (by positivity : (0 : ℝ) ≤ 8000 * ut)
    have h60 : 60 * Real.log (q_star : ℝ) ≤
        8000 * ut * ((Real.log (q_star : ℝ) / (16 * Real.log t)) * (Real.log t / (8 * ut))) := by
      have heq : 8000 * ut * ((Real.log (q_star : ℝ) / (16 * Real.log t)) *
          (Real.log t / (8 * ut))) = (125 / 2 : ℝ) * Real.log (q_star : ℝ) := by
        field_simp [hlogt_pos.ne', show (ut : ℝ) ≠ 0 by positivity]; ring
      rw [heq]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q_star)]
    have hsub_Pz := Finset.sum_le_sum_of_subset_of_nonneg hPz_sub
      (f := fun p ↦ g p * (Real.log (p : ℝ) / (p : ℝ)) *
        (defectSum g t - defectSum g (t / (p : ℝ))))
      fun p hp _ ↦ mul_nonneg (mul_nonneg (hb p (Nat.mem_primesLE.mp hp).2).1
        (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_lt.le))
          (Nat.cast_nonneg p)))
        (sub_nonneg.mpr (defectSum_mono hb (_root_.div_le_self ht0.le
          (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hp).2.one_lt.le))))
    have hmert_qs : (∑ q ∈ Nat.primesLE q_star,
          (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) + 7 ≤ 60 * Real.log (q_star : ℝ) := by
      have h1 : ∑ q ∈ Nat.primesLE q_star, (1 - g q) * (Real.log (q : ℝ) / (q : ℝ)) ≤
          ∑ q ∈ Nat.primesLE q_star, Real.log (q : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum fun q hq ↦ mul_le_of_le_one_left
          (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primesLE.mp hq).2.one_lt.le))
            (Nat.cast_nonneg q)) (sub_le_self _ (hb q (Nat.mem_primesLE.mp hq).2).1)
      have h2 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hqs2)).2
      rw [Nat.floor_natCast] at h2
      linarith [hlog2.trans_le (Real.log_le_log two_pos hqs2)]
    exact hmert_qs.trans (h60.trans (hm.trans (mul_le_mul_of_nonneg_left hsub_Pz (by positivity))))
  have hhalf2 : (∑ q ∈ (Finset.Ioc q_star ⌊t⌋₊).filter Nat.Prime,
        (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) ≤
      8000 * ut * ∑ p ∈ Nat.primesLE ⌊t⌋₊,
        g p * (Real.log (p : ℝ) / (p : ℝ)) * (defectSum g t - defectSum g (t / (p : ℝ))) := by
    rw [fubini_defect_sum g ht0]
    have hsub_hi : (Finset.Ioc q_star ⌊t⌋₊).filter Nat.Prime ⊆ Nat.primesLE ⌊t⌋₊ :=
      fun _ hq ↦ Nat.mem_primesLE.mpr
        ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2, (Finset.mem_filter.mp hq).2⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun q hq _ ↦
        mul_nonneg (div_nonneg (sub_nonneg.mpr (hb q (Nat.mem_primesLE.mp hq).2).2)
          (Nat.cast_nonneg q))
          (Finset.sum_nonneg fun p hp ↦ mul_nonneg (hb p (Finset.mem_filter.mp hp).2).1
            (div_nonneg (Real.log_natCast_nonneg p)
              (Nat.cast_nonneg p)))) (by positivity : (0 : ℝ) ≤ 8000 * ut))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
    obtain ⟨hqI, hq_pr⟩ := Finset.mem_filter.mp hq
    have hgood_q : Real.log (q : ℝ) / (80 * ut) ≤ primeLogMassIoc g (t / (q : ℝ)) t := by
      by_cases hqz10 : q ≤ ⌊z10⌋₊
      · have hge16 : Real.log (q : ℝ) / 16 ≤ primeLogMassIoc g (t / (q : ℝ)) t := by
          by_contra hlt16
          exact not_le_of_gt (Finset.mem_Ioc.mp hqI).1
            (Finset.le_max' B_bad q (Finset.mem_filter.mpr
              ⟨Nat.mem_primesLE.mpr ⟨hqz10, hq_pr⟩, lt_of_not_ge hlt16⟩))
        exact (div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.mpr hq_pr.one_lt.le))
          (by positivity) (by linarith)).trans hge16
      · exact iq_ge_of_gt_floor hdyadic hb ht1 hlog_z_gt htz_gt_2T0 hsub2 (hsub_hi hq)
          (lt_of_not_ge hqz10)
    have hm := mul_le_mul_of_nonneg_left hgood_q
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 8000 * ut)
        (div_nonneg (sub_nonneg.mpr (hb q hq_pr).2) (Nat.cast_nonneg q)))
    have hlhs : (1 - g q) * (Real.log (q : ℝ) / (q : ℝ)) ≤
        (8000 * ut * ((1 - g q) / (q : ℝ))) * (Real.log (q : ℝ) / (80 * ut)) := by
      have heq : (8000 * ut * ((1 - g q) / (q : ℝ))) * (Real.log (q : ℝ) / (80 * ut)) =
          100 * ((1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) := by
        field_simp [show (ut : ℝ) ≠ 0 by positivity]; ring
      have hterm_nn : 0 ≤ (1 - g q) * (Real.log (q : ℝ) / (q : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr (hb q hq_pr).2)
          (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hq_pr.one_lt.le)) (Nat.cast_nonneg q))
      linarith
    exact hlhs.trans (hm.trans_eq (by ring))
  have hzt : z ≤ t := by
    conv_rhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (div_le_one_of_le₀ (by linarith) (by positivity))
  have hqs_le_t : q_star ≤ ⌊t⌋₊ := hqs_le_z10.trans (Nat.floor_mono (hz10_lt_z.le.trans hzt))
  have hsub_qs : Nat.primesLE q_star ⊆ Nat.primesLE ⌊t⌋₊ := fun _ hq ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hq).1.trans hqs_le_t, (Nat.mem_primesLE.mp hq).2⟩
  have hW_part : (∑ q ∈ Nat.primesLE ⌊t⌋₊, (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) =
      (∑ q ∈ Nat.primesLE q_star, (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) +
      ∑ q ∈ (Finset.Ioc q_star ⌊t⌋₊).filter Nat.Prime,
        (1 - g q) * (Real.log (q : ℝ) / (q : ℝ)) := by
    rw [← Finset.sum_sdiff hsub_qs, primesLE_sdiff_eq_Ioc_filter, add_comm]
  linarith

private lemma beat_W_of_small_defect {T₀ : ℝ} (hdyadic : dyadicPrimeBound T₀)
    {g : ArithmeticFunction ℝ} (hb : primeBounded01 g) {t : ℝ} (ht1 : 1 ≤ t)
    (hA_gt : 1 / 8 < defectSum g t) (hlog_z_gt : 60 < Real.log (topScale g t))
    (htz_gt_2T0 : 2 * T₀ < t / topScale g t)
    (hz10_lt_z : (topScale g t) ^ (1 / 10 : ℝ) < topScale g t)
    (hsub2 : defectSum g t - defectSum g (t / topScale g t) < 1 / (1000 * defectScale g t)) :
    (∑ q ∈ Nat.primesLE ⌊t⌋₊, (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))) + 7 ≤
      16000 * defectScale g t * ∑ p ∈ Nat.primesLE ⌊t⌋₊,
        g p * (Real.log (p : ℝ) / (p : ℝ)) * (defectSum g t - defectSum g (t / (p : ℝ))) := by
  set ut := defectScale g t; set z10 : ℝ := (topScale g t) ^ (1 / 10 : ℝ)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hut1 : 1 ≤ ut := Real.one_le_exp (defectSum_nonneg hb t)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set B_bad := (Nat.primesLE ⌊z10⌋₊).filter
    (fun (q : ℕ) ↦ primeLogMassIoc g (t / (q : ℝ)) t < Real.log (q : ℝ) / 16)
  by_cases hB_empty : B_bad = ∅
  · rw [fubini_defect_sum g ht0]
    have hall_good : ∀ q ∈ Nat.primesLE ⌊t⌋₊,
        Real.log (q : ℝ) / (80 * ut) ≤ primeLogMassIoc g (t / (q : ℝ)) t := fun q hq ↦ by
      by_cases hqz10 : q ≤ ⌊z10⌋₊
      · have hq_pr := (Nat.mem_primesLE.mp hq).2
        have hge16 : Real.log (q : ℝ) / 16 ≤ primeLogMassIoc g (t / (q : ℝ)) t := by
          by_contra hlt16
          have hmem : q ∈ B_bad := Finset.mem_filter.mpr
            ⟨Nat.mem_primesLE.mpr ⟨hqz10, hq_pr⟩, lt_of_not_ge hlt16⟩
          simp [hB_empty] at hmem
        exact (div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.mpr hq_pr.one_lt.le))
          (by positivity) (by linarith)).trans hge16
      · exact iq_ge_of_gt_floor hdyadic hb ht1 hlog_z_gt htz_gt_2T0 hsub2 hq (lt_of_not_ge hqz10)
    set W := ∑ q ∈ Nat.primesLE ⌊t⌋₊, (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))
    have h200W : 200 * W ≤ 16000 * ut *
        ∑ q ∈ Nat.primesLE ⌊t⌋₊, ((1 - g q) / (q : ℝ)) * primeLogMassIoc g (t / (q : ℝ)) t := by
      dsimp [W]; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
      have hm := mul_le_mul_of_nonneg_left (hall_good q hq)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 16000 * ut)
          (div_nonneg (sub_nonneg.mpr (hb q (Nat.mem_primesLE.mp hq).2).2) (Nat.cast_nonneg q)))
      refine (le_of_eq ?_).trans (hm.trans_eq (by ring))
      field_simp [show (ut : ℝ) ≠ 0 by positivity]; ring
    have hW_ge : (1 / 2 : ℝ) * defectSum g t ≤ W := by
      dsimp [defectSum, W]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq_pr := (Nat.mem_primesLE.mp hq).2
      have hlogq : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) :=
        hlog2.le.trans (Real.log_le_log two_pos (Nat.ofNat_le_cast.mpr hq_pr.two_le))
      exact (mul_le_mul_of_nonneg_right hlogq
        (div_nonneg (sub_nonneg.mpr (hb q hq_pr).2) (Nat.cast_nonneg q))).trans_eq (by ring)
    linarith
  · exact beat_W_of_bad_nonempty hdyadic hb ht1 hlog_z_gt htz_gt_2T0 hz10_lt_z hsub2
      (Finset.nonempty_iff_ne_empty.mpr hB_empty)

private lemma inductive_step_small_defect {T₀ M₀ : ℝ} (hT₀_ge4 : 4 ≤ T₀)
    (hdyadic : dyadicPrimeBound T₀) (hM₀ : max 64000 (160 * Real.log (2 * T₀ + 2)) ≤ M₀)
    {g : ArithmeticFunction ℝ} (hb : primeBounded01 g) {t : ℝ} (ht10 : 10 ≤ t)
    (hA_gt : 1 / 8 < defectSum g t) (hΦ_lt : defectPenalty M₀ g t < Real.log t)
    (hsub2 : defectSum g t - defectSum g (t / topScale g t) < 1 / (1000 * defectScale g t)) :
    Real.log t ≤ ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ)) *
      Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) := by
  set ut := defectScale g t; set z : ℝ := topScale g t; set z10 : ℝ := z ^ (1 / 10 : ℝ)
  have hM₀_64 : 64000 ≤ M₀ := (le_max_left _ _).trans hM₀
  have hM₀_log : 160 * Real.log (2 * T₀ + 2) ≤ M₀ := (le_max_right _ _).trans hM₀
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hut1 : 1 ≤ ut := Real.one_le_exp (defectSum_nonneg hb t)
  have hlog2ut : (1 / 2 : ℝ) < Real.log (2 * ut) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos (by linarith))
  have hlogt_gt : (M₀ / 2) * ut < Real.log t :=
    ((by linarith : (M₀ / 2) * ut ≤ M₀ * ut * (1 / 2)).trans_lt
      (mul_lt_mul_of_pos_left hlog2ut (by positivity))).trans hΦ_lt
  have hz_pos : 0 < z := Real.rpow_pos_of_pos ht0 _
  have hlog_z : Real.log z = Real.log t / (8 * ut) := by
    dsimp [z, topScale]; rw [Real.log_rpow ht0]; ring
  have hlog_z_gt : M₀ / 16 < Real.log z := by rw [hlog_z, lt_div_iff₀ (by positivity)]; linarith
  have hlog_z10 : Real.log z10 = Real.log z / 10 := by dsimp [z10]; rw [Real.log_rpow hz_pos]; ring
  have hz10_gt_2T0 : 2 * T₀ + 2 < z10 := by
    have hexp := Real.exp_lt_exp.mpr (by linarith : Real.log (2 * T₀ + 2) < Real.log z10)
    rwa [Real.exp_log (by linarith), Real.exp_log (by positivity)] at hexp
  have hz_gt1 : 1 < z := by
    rw [← Real.exp_zero, ← Real.exp_log hz_pos]; exact Real.exp_lt_exp.mpr (by linarith)
  have hz10_lt_z : z10 < z := by
    dsimp [z10]; conv_rhs => rw [← Real.rpow_one z]
    exact Real.rpow_lt_rpow_of_exponent_lt hz_gt1 (by norm_num)
  have htz_gt_2T0 : 2 * T₀ < t / z := by
    have hzz : z ≤ t / z := by
      rw [le_div_iff₀ hz_pos, ← sq]
      have hsq : z ^ (2 : ℕ) = t ^ (2 / (8 * ut)) := by
        change (t ^ (1 / (8 * ut))) ^ (2 : ℕ) = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; push_cast; ring_nf
      rw [hsq]; conv_rhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (div_le_one_of_le₀ (by linarith) (by positivity))
    linarith
  have hexp_lin : ∀ p ∈ Nat.primesLE ⌊t⌋₊,
      16000 * ut * (defectSum g t - defectSum g (t / (p : ℝ))) ≤
        Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) - 1 := fun p hp ↦ by
    have hp_pr := (Nat.mem_primesLE.mp hp).2
    set dp := defectSum g t - defectSum g (t / (p : ℝ))
    have hdp_le_ut : dp ≤ ut := (sub_le_self _ (defectSum_nonneg hb _)).trans
      (by dsimp [ut, defectScale]; linarith [Real.add_one_le_exp (defectSum g t)])
    have hphi_p := phi_diff_lower hM₀_64 hb
      (_root_.div_le_self ht0.le (Nat.one_le_cast.mpr hp_pr.one_lt.le))
    by_cases hdp1 : dp ≤ 1
    · rw [min_eq_left hdp1] at hphi_p
      have hdp_nn : 0 ≤ dp := sub_nonneg.mpr (defectSum_mono hb
        (_root_.div_le_self ht0.le (Nat.one_le_cast.mpr hp_pr.one_lt.le)))
      have hm1 : 32000 * ut * dp ≤ (M₀ / 2) * ut * dp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hdp_nn
      have hm2 := mul_le_mul hm1 hlog2ut.le (by norm_num) (by positivity)
      linarith [Real.add_one_le_exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ)))]
    · rw [min_eq_right (le_of_not_ge hdp1)] at hphi_p
      have hm1 : 32000 * ut ≤ (M₀ / 2) * ut * 1 := by nlinarith
      have hm2 := mul_le_mul hm1 hlog2ut.le (by norm_num) (by positivity)
      have h16k : 16000 * ut ≤ defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ)) := by
        linarith
      nlinarith [exp_sub_one_ge_quarter_sq (by positivity : 0 ≤ 16000 * ut),
        sub_le_sub_right (Real.exp_le_exp.mpr h16k) 1]
  have hbeat_W := beat_W_of_small_defect hdyadic hb ht1 hA_gt (by linarith) htz_gt_2T0 hz10_lt_z
    hsub2
  set W := ∑ q ∈ Nat.primesLE ⌊t⌋₊, (1 - g q) * (Real.log (q : ℝ) / (q : ℝ))
  have hmert1 := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le
    (by linarith : 2 ≤ t))).1
  have hsplit_W : ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ)) =
      (∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ)) - W := by
    dsimp [W]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin_sum : 16000 * ut * ∑ p ∈ Nat.primesLE ⌊t⌋₊,
        g p * (Real.log (p : ℝ) / (p : ℝ)) * (defectSum g t - defectSum g (t / (p : ℝ))) ≤
      ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ)) *
        (Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pr := (Nat.mem_primesLE.mp hp).2
    exact (by ring : 16000 * ut * (g p * (Real.log (p : ℝ) / (p : ℝ)) * _) =
      (g p * (Real.log (p : ℝ) / (p : ℝ))) * (16000 * ut * _)).trans_le
      (mul_le_mul_of_nonneg_left (hexp_lin p hp) (mul_nonneg (hb p hp_pr).1
        (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_lt.le)) (Nat.cast_nonneg p))))
  have hexpand : ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ)) *
        Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) =
      (∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ))) +
      ∑ p ∈ Nat.primesLE ⌊t⌋₊, g p * (Real.log (p : ℝ) / (p : ℝ)) *
        (Real.exp (defectPenalty M₀ g t - defectPenalty M₀ g (t / (p : ℝ))) - 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-! ### Main Hildebrand Lower-Bound Theorems -/

/-- **Hildebrand-type Dickman lower bound for completely multiplicative functions** (`ρ` form):
there exist absolute constants $c > 0$ and $K \ge 1$ such that for every completely multiplicative
$g : \mathrm{ArithmeticFunction}\ \mathbb{R}$ satisfying $0 \le g(p) \le 1$ on all primes $p$ and
every $x \ge 1$,
$$c x \rho\Bigl(K \exp\Bigl(\sum_{p \le x} \frac{1 - g(p)}{p}\Bigr)\Bigr)
  \le \sum_{1 \le n \le x} g(n).$$ -/
theorem exists_sum_completelyMultiplicative_ge_dickmanRho :
    ∃ c > 0, ∃ K ≥ 1,
      ∀ g : ArithmeticFunction ℝ, g.IsCompletelyMultiplicative →
        (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1) →
        ∀ x : ℝ, 1 ≤ x →
          c * x * dickmanRho (K * Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ))) ≤
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n := by
  obtain ⟨T₀, hT₀_ge4, hdyadic⟩ := exists_dyadic_sum_prime_log_div_ge
  set M₀ : ℝ := max 64000 (160 * Real.log (2 * T₀ + 2))
  have hM₀_64 : 64000 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith
  set X₀ : ℝ := max 10 (Real.exp M₀)
  set c₀ : ℝ := min (1 / 8) (1 / X₀)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le1 : c₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set K : ℝ := 2 * M₀
  refine ⟨c₀, hc₀_pos, K, by dsimp [K]; linarith, fun g hg hb x hx1 ↦ ?_⟩
  let u : ℝ → ℝ := fun t ↦ Real.exp (defectSum g t)
  let Φ : ℝ → ℝ := fun v ↦ M₀ * v * Real.log (2 * v)
  let m_fn : ℝ → ℝ := fun t ↦ (1 / t) * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, g n
  have hm_ge_inv : ∀ t : ℝ, 1 ≤ t → 1 / t ≤ m_fn t := fun t ht1 ↦ by
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊t⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff t).mpr ht1⟩
    have hsum_ge1 : (1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, g n :=
      hg.map_one.symm.trans_le (Finset.single_le_sum (fun n hn ↦
        (apply_mem_Icc_of_isCompletelyMultiplicative hg hb (Finset.mem_Icc.mp hn).1).1) h1_mem)
    exact (mul_one (1 / t)).symm.trans_le
      (mul_le_mul_of_nonneg_left hsum_ge1 (one_div_nonneg.mpr (zero_le_one.trans ht1)))
  have hΦ_nn : ∀ t : ℝ, 0 ≤ Φ (u t) := fun t ↦ by
    have hu1 : 1 ≤ u t := Real.one_le_exp (defectSum_nonneg hb t)
    exact mul_nonneg (mul_nonneg hM₀_pos.le (by linarith)) (Real.log_nonneg (by linarith))
  have hind : ∀ N : ℕ, ∀ t : ℝ, 1 ≤ t → ⌊t⌋₊ = N → c₀ * Real.exp (-Φ (u t)) ≤ m_fn t := by
    intro N; induction N using Nat.strongRecOn with
    | ind N ih =>
      intro t ht1 hfl
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      have hexp_le1 : Real.exp (-Φ (u t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hΦ_nn t])
      by_cases htX : t ≤ X₀
      · exact (mul_le_of_le_one_right hc₀_pos.le hexp_le1).trans
          ((min_le_right _ _).trans ((one_div_le_one_div_of_le ht0 htX).trans (hm_ge_inv t ht1)))
      · push Not at htX
        have ht10 : 10 ≤ t := (le_max_left 10 (Real.exp M₀)).trans htX.le
        by_cases hA_small : defectSum g t ≤ 1 / 8
        · have hstepA := sum_ge_one_eighth_of_defect_le hg hb ht10 hA_small
          have hm8 : (1 / 8 : ℝ) ≤ m_fn t := by
            dsimp [m_fn]; rw [one_div_mul_eq_div, le_div_iff₀ ht0]; linarith
          exact (mul_le_of_le_one_right hc₀_pos.le hexp_le1).trans ((min_le_left _ _).trans hm8)
        · push Not at hA_small
          by_cases hΦ_large : Real.log t ≤ Φ (u t)
          · exact (mul_le_of_le_one_left (Real.exp_pos (-Φ (u t))).le hc₀_le1).trans
              ((Real.exp_le_exp.mpr (by linarith : -Φ (u t) ≤ -Real.log t)).trans
                ((by rw [Real.exp_neg, Real.exp_log ht0, one_div] : Real.exp (-Real.log t) =
                  1 / t).trans_le (hm_ge_inv t ht1)))
          · push Not at hΦ_large
            have hut1 : 1 ≤ u t := Real.one_le_exp (defectSum_nonneg hb t)
            have hlog2ut : (1 / 2 : ℝ) < Real.log (2 * u t) :=
              (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
                (Real.log_le_log two_pos (by linarith))
            have hlogt_gt : (M₀ / 2) * u t < Real.log t :=
              ((by linarith : (M₀ / 2) * u t ≤ M₀ * u t * (1 / 2)).trans_lt
                (mul_lt_mul_of_pos_left hlog2ut (by positivity))).trans hΦ_large
            have hlogt_pos : 0 < Real.log t := by
              linarith [show (0 : ℝ) < (M₀ / 2) * u t by positivity]
            have hlog_z60 : 60 < Real.log t / (8 * u t) := by
              rw [lt_div_iff₀ (by positivity)]; nlinarith
            have hstepB : ∑ p ∈ Nat.primesLE ⌊t⌋₊,
                g p * (Real.log (p : ℝ) / (p : ℝ)) * m_fn (t / (p : ℝ)) ≤
                Real.log t * m_fn t := by
              have hmul := mul_le_mul_of_nonneg_left
                (sum_prime_log_mul_sum_le_log_mul_sum hg hb ht1) (one_div_nonneg.mpr ht0.le)
              refine (le_of_eq ?_).trans (hmul.trans_eq (by dsimp [m_fn]; ring))
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
              dsimp [m_fn]; field_simp [ht0.ne', hp_pos.ne']
            have hIH_prime : ∀ p ∈ Nat.primesLE ⌊t⌋₊,
                c₀ * Real.exp (-Φ (u t)) * Real.exp (Φ (u t) - Φ (u (t / (p : ℝ)))) ≤
                  m_fn (t / (p : ℝ)) := fun p hp ↦ by
              obtain ⟨hpN, hp_pr⟩ := Nat.mem_primesLE.mp hp
              have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
              have htp1 : 1 ≤ t / (p : ℝ) := (one_le_div hp_pos).mpr
                ((Nat.cast_le.mpr hpN).trans (Nat.floor_le ht0.le))
              have hfl_lt : ⌊t / (p : ℝ)⌋₊ < N := by
                have htp_le := div_le_div_of_nonneg_left ht0.le two_pos
                  (Nat.ofNat_le_cast.mpr hp_pr.two_le)
                have h2 : ⌊t / 2⌋₊ ≤ N / 2 := by
                  rw [Nat.le_div_iff_mul_le two_pos, ← hfl]
                  refine (Nat.le_floor_iff ht0.le).mpr ?_
                  push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ t / 2)]
                have h1 := (Nat.floor_mono htp_le).trans h2
                have hN10 : 10 ≤ N := hfl ▸ (Nat.le_floor_iff ht0.le).mpr ht10
                omega
              have hih := ih ⌊t / (p : ℝ)⌋₊ hfl_lt (t / (p : ℝ)) htp1 rfl
              rwa [mul_assoc, ← Real.exp_add, show -Φ (u t) + (Φ (u t) - Φ (u (t / (p : ℝ)))) =
                -Φ (u (t / (p : ℝ))) by ring]
            have hmain_sum : Real.log t ≤ ∑ p ∈ Nat.primesLE ⌊t⌋₊,
                g p * (Real.log (p : ℝ) / (p : ℝ)) *
                  Real.exp (Φ (u t) - Φ (u (t / (p : ℝ)))) := by
              by_cases hsub1 : 1 / (1000 * u t) ≤
                  defectSum g t - defectSum g (t / t ^ (1 / (8 * u t)))
              · exact inductive_step_large_defect hM₀_64 hb ht1 hlog_z60 hsub1
              · exact inductive_step_small_defect hT₀_ge4 hdyadic le_rfl hb ht10 hA_small
                  hΦ_large (lt_of_not_ge hsub1)
            have h1 := mul_le_mul_of_nonneg_left hmain_sum
              (mul_nonneg hc₀_pos.le (Real.exp_pos (-Φ (u t))).le)
            have h2 : (c₀ * Real.exp (-Φ (u t))) * (∑ p ∈ Nat.primesLE ⌊t⌋₊,
                g p * (Real.log (p : ℝ) / (p : ℝ)) * Real.exp (Φ (u t) - Φ (u (t / (p : ℝ))))) ≤
                ∑ p ∈ Nat.primesLE ⌊t⌋₊,
                  g p * (Real.log (p : ℝ) / (p : ℝ)) * m_fn (t / (p : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp_pr := (Nat.mem_primesLE.mp hp).2
              exact (by ring : (c₀ * Real.exp (-Φ (u t))) *
                  (g p * (Real.log (p : ℝ) / (p : ℝ)) * _) =
                  (g p * (Real.log (p : ℝ) / (p : ℝ))) *
                    (c₀ * Real.exp (-Φ (u t)) * _)).trans_le
                (mul_le_mul_of_nonneg_left (hIH_prime p hp) (mul_nonneg (hb p hp_pr).1
                  (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_lt.le))
                    (Nat.cast_nonneg p))))
            exact le_of_mul_le_mul_left
              ((mul_comm (Real.log t) (c₀ * Real.exp (-Φ (u t))) ▸ h1).trans (h2.trans hstepB))
              hlogt_pos
  have hstepC := hind ⌊x⌋₊ x hx1 rfl
  have hux1 : 1 ≤ u x := Real.one_le_exp (defectSum_nonneg hb x)
  have hKux1 : 1 ≤ K * u x := by dsimp [K]; nlinarith
  have hrho_le : dickmanRho (K * u x) ≤ Real.exp (-Φ (u x)) := by
    refine (dickmanRho_le_exp_neg_mul_log_add_two_mul hKux1).trans (Real.exp_le_exp.mpr ?_)
    have hlogM : 2 ≤ Real.log M₀ := by
      have hexp2 : Real.exp 2 ≤ M₀ := by
        have : Real.exp 2 ≤ (9 : ℝ) := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
        linarith
      simpa using Real.log_le_log (Real.exp_pos 2) hexp2
    have hlog_eq : Real.log (K * u x) = Real.log M₀ + Real.log (2 * u x) := by
      dsimp [K]; rw [show 2 * M₀ * u x = M₀ * (2 * u x) by ring,
        Real.log_mul hM₀_pos.ne' (by positivity)]
    dsimp [Φ, K] at hlog_eq ⊢; rw [hlog_eq]
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ 2 * u x)]
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  dsimp [m_fn] at hstepC
  have hm := mul_le_mul_of_nonneg_left hstepC hx0.le
  rw [← mul_assoc x (1 / x), mul_one_div_cancel hx0.ne', one_mul] at hm
  exact (mul_le_mul_of_nonneg_left hrho_le (mul_nonneg hc₀_pos.le hx0.le)).trans
    ((by ring : c₀ * x * Real.exp (-Φ (u x)) = x * (c₀ * Real.exp (-Φ (u x)))).trans_le hm)

/-- **Hildebrand-type Dickman lower bound for completely multiplicative functions** (`σ_-` form):
there exist absolute constants $c > 0$ and $K \ge 1$ such that for every completely multiplicative
$g : \mathrm{ArithmeticFunction}\ \mathbb{R}$ satisfying $0 \le g(p) \le 1$ on all primes $p$ and
every $x \ge 1$,
$$c x \left(\prod_{p \le x} \Bigl(1 - \frac{1}{p}\Bigr)\Bigl(1 - \frac{g(p)}{p}\Bigr)^{-1}\right)
  \sigma_-\Bigl(K \exp\Bigl(\sum_{p \le x} \frac{1 - g(p)}{p}\Bigr)\Bigr)
  \le \sum_{1 \le n \le x} g(n).$$ -/
theorem exists_sum_completelyMultiplicative_ge_dickmanSigmaMinus :
    ∃ c > 0, ∃ K ≥ 1,
      ∀ g : ArithmeticFunction ℝ, g.IsCompletelyMultiplicative →
        (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ 1) →
        ∀ x : ℝ, 1 ≤ x →
          c * x *
            (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) * (1 - g p / (p : ℝ))⁻¹) *
            dickmanSigmaMinus (K * Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ))) ≤
              ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n := by
  obtain ⟨c₀, hc₀_pos, K, hK_ge1, hrho⟩ := exists_sum_completelyMultiplicative_ge_dickmanRho
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  refine ⟨c₀ / K, div_pos hc₀_pos hK_pos, K, hK_ge1, fun g hg hb x hx1 ↦ ?_⟩
  set A := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - g p) / (p : ℝ)
  set P := ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) * (1 - g p / (p : ℝ))⁻¹
  have hP_le : P * Real.exp A ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right (prod_one_sub_inv_mul_inv_le_exp_neg_sum hb x)
      (Real.exp_pos A).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  calc (c₀ / K) * x * P * dickmanSigmaMinus (K * Real.exp A)
      = c₀ * x * (P * Real.exp A) * dickmanRho (K * Real.exp A) := by
        rw [dickmanSigmaMinus_def]; field_simp [hK_pos.ne']
    _ ≤ c₀ * x * 1 * dickmanRho (K * Real.exp A) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP_le (mul_nonneg hc₀_pos.le (zero_le_one.trans hx1)))
          (dickmanRho_nonneg _)
    _ = c₀ * x * dickmanRho (K * Real.exp A) := by ring
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n := hrho g hg hb x hx1

end ArithmeticFunction

/-! ### Specialization to `P`-Factored Integers `Nat.factoredNumbersIcc` -/

namespace Nat

private lemma sum_primeSetIndicator_eq_card_factoredNumbersIcc (P : Finset ℕ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.primeSetIndicator (P : Set ℕ) n =
      ((Nat.factoredNumbersIcc P N).card : ℝ) := by
  classical
  rw [Nat.factoredNumbersIcc_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [ArithmeticFunction.primeSetIndicator_apply_of_ne_zero hn0, Nat.cast_ite]
  simp only [Finset.subset_iff, Finset.mem_coe, Nat.cast_one, Nat.cast_zero]

private lemma sum_one_sub_primeSetIndicator_div_eq (P : Finset ℕ) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, (1 - ArithmeticFunction.primeSetIndicator (P : Set ℕ) p) / (p : ℝ) =
      ∑ p ∈ (Nat.primesLE N).filter (· ∉ P), 1 / (p : ℝ) := by
  classical
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [ArithmeticFunction.primeSetIndicator_prime (Nat.mem_primesLE.mp hp).2]
  by_cases hpP : p ∈ P <;> simp [hpP]

/-- **Hildebrand-type Dickman lower bound for `Nat.factoredNumbersIcc`** (`ρ` form): there exist
absolute constants $c > 0$ and $K \ge 1$ such that for every finite set $P \subseteq \mathbb{N}$ and
every $x \ge 1$,
$$c x \rho\Bigl(K \exp\Bigl(\sum_{\substack{p \le x \\ p \notin P}} \frac{1}{p}\Bigr)\Bigr)
  \le \bigl|\mathcal{E}_P(\lfloor x \rfloor_+)\bigr|.$$ -/
theorem exists_card_factoredNumbersIcc_ge_dickmanRho :
    ∃ c > 0, ∃ K ≥ 1, ∀ (P : Finset ℕ) (x : ℝ), 1 ≤ x →
      c * x * dickmanRho
          (K * Real.exp (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∉ P), 1 / (p : ℝ))) ≤
        ((Nat.factoredNumbersIcc P ⌊x⌋₊).card : ℝ) := by
  obtain ⟨c, hc_pos, K, hK_ge1, hgen⟩ :=
    ArithmeticFunction.exists_sum_completelyMultiplicative_ge_dickmanRho
  refine ⟨c, hc_pos, K, hK_ge1, fun P x hx1 ↦ ?_⟩
  have hstep := hgen (ArithmeticFunction.primeSetIndicator (P : Set ℕ))
    (ArithmeticFunction.isCompletelyMultiplicative_primeSetIndicator _)
    (fun p _ ↦ ArithmeticFunction.primeSetIndicator_mem_Icc _ p) x hx1
  rwa [sum_primeSetIndicator_eq_card_factoredNumbersIcc,
    sum_one_sub_primeSetIndicator_div_eq] at hstep

/-- **Hildebrand-type Dickman lower bound for `Nat.factoredNumbersIcc`** (`σ_-` form): there exist
absolute constants $c > 0$ and $K \ge 1$ such that for every finite set $P \subseteq \mathbb{N}$ and
every $x \ge 1$,
$$c x \left(\prod_{\substack{p \le x \\ p \notin P}} \Bigl(1 - \frac{1}{p}\Bigr)\right)
  \sigma_-\Bigl(K \exp\Bigl(\sum_{\substack{p \le x \\ p \notin P}} \frac{1}{p}\Bigr)\Bigr)
  \le \bigl|\mathcal{E}_P(\lfloor x \rfloor_+)\bigr|.$$ -/
theorem exists_card_factoredNumbersIcc_ge_dickmanSigmaMinus :
    ∃ c > 0, ∃ K ≥ 1, ∀ (P : Finset ℕ) (x : ℝ), 1 ≤ x →
      c * x * (∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∉ P), (1 - 1 / (p : ℝ))) *
          dickmanSigmaMinus
            (K * Real.exp (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∉ P), 1 / (p : ℝ))) ≤
        ((Nat.factoredNumbersIcc P ⌊x⌋₊).card : ℝ) := by
  obtain ⟨c, hc_pos, K, hK_ge1, hgen⟩ :=
    ArithmeticFunction.exists_sum_completelyMultiplicative_ge_dickmanSigmaMinus
  refine ⟨c, hc_pos, K, hK_ge1, fun P x hx1 ↦ ?_⟩
  classical
  let g := ArithmeticFunction.primeSetIndicator (P : Set ℕ)
  have hstep := hgen g (ArithmeticFunction.isCompletelyMultiplicative_primeSetIndicator _)
    (fun p _ ↦ ArithmeticFunction.primeSetIndicator_mem_Icc _ p) x hx1
  have hprod_P : (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) * (1 - g p / (p : ℝ))⁻¹) =
      ∏ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· ∉ P), (1 - 1 / (p : ℝ)) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp_pr.two_le
    have h1_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
      linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
    dsimp [g]; rw [ArithmeticFunction.primeSetIndicator_prime hp_pr]
    by_cases hpP : p ∈ P <;> [ simp [hpP, mul_inv_cancel₀ h1_ne]; simp [hpP] ]
  rwa [sum_primeSetIndicator_eq_card_factoredNumbersIcc,
    sum_one_sub_primeSetIndicator_div_eq, hprod_P] at hstep

end Nat
