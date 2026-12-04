/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.NumberTheory.EulerProduct.PrimeDirichletTail
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Elementary Zeta Bounds, Log-Euler Products, and Divisor Rankin Estimates

This module develops explicit elementary zeta and Euler-product tail bounds, smooth prime-ratio
bounds, logarithmic-power decay estimates, deterministic prime log-Euler product approximations,
and Rankin-type second-moment divisor bounds over $P$-smooth integers, proved unconditionally
under standard Lean axioms:

- finite Euler-product identities and absolute summability over `Nat.factoredNumbers`;
- elementary $p$-series summability and explicit bound $\sum_{n \ge 1} n^{-(1+t)} \le 1 + t^{-1}$,
  with finite Euler-product and arbitrary $k$-th power tail corollaries;
- smooth prime-ratio bound
  $\prod_{p \le \lfloor y \rfloor} ((1 - p^{-s_2}) / (1 - p^{-s_1}))^k
  \le \exp(16 k (s_2 - s_1) \sqrt{y})$ for $y \ge 1$ and $1/2 \le s_1 \le s_2$
  (via `EulerProduct.sum_primesLE_log_div_sqrt_le`), and logarithmic-power decay
  $x^{-t} (1 + t^{-1})^k \le (\log x)^{-k}$ for $t \ge 2k \log\log x / \log x$;
- deterministic prime log-Euler product approximation
  $\prod_{p \le P} (1 - f(p) p^{-s})^{-1} = \exp\bigl(\sum_{p \le P} f(p) p^{-s} +
  \frac{1}{2} \sum_{p \le P} f(p)^2 p^{-2s} + E\bigr)$ for $s > 1/3$ and $|f(p)| \le 1$;
- Rankin second-moment Euler-product and uniform bounds for parity-constrained smooth pairs and
  four-tuples.

## Main results

- **Finite Euler products**:
  `PaperLib.NumberTheory.Analytic.summable_factoredNumbers_rpow_neg`,
  `PaperLib.NumberTheory.Analytic.summable_factoredNumbers_mul_rpow_neg`,
  `PaperLib.NumberTheory.Analytic.prod_primesLE_one_sub_mul_inv_eq_tsum_factoredNumbers`.
- **Elementary zeta and Euler-product tail bounds**:
  `PaperLib.NumberTheory.Analytic.summable_one_div_nat_add_one_rpow`,
  `PaperLib.NumberTheory.Analytic.tsum_one_div_nat_add_one_rpow_le`,
  `PaperLib.NumberTheory.Analytic.prod_primesLE_one_sub_inv_rpow_inv_le`,
  `PaperLib.NumberTheory.Analytic.prod_primesLE_filter_one_sub_inv_rpow_inv_pow_le`.
- **Smooth prime-ratio cancellation and log-power decay**:
  `PaperLib.NumberTheory.Analytic.prod_primesLE_one_sub_rpow_div_le`,
  `PaperLib.NumberTheory.Analytic.prod_primesLE_one_sub_rpow_div_pow_le`,
  `PaperLib.NumberTheory.Analytic.rpow_neg_mul_one_add_inv_pow_le`.
- **Deterministic prime log-Euler product approximation**:
  `PaperLib.NumberTheory.Analytic.exists_abs_le_prod_primesLE_one_sub_inv_eq_exp`.
- **Rankin second-moment bounds**:
  `PaperLib.NumberTheory.Analytic.summable_rankin_pair_sum`,
  `PaperLib.NumberTheory.Analytic.rankin_pair_sum_le_prod_primesLE`,
  `PaperLib.NumberTheory.Analytic.prod_primesLE_sq_mul_rankin_pair_sum_le`,
  `PaperLib.NumberTheory.Analytic.summable_rankin_four_tuple_sum`,
  `PaperLib.NumberTheory.Analytic.rankin_four_tuple_sum_le_prod_primesLE`,
  `PaperLib.NumberTheory.Analytic.prod_primesLE_sq_mul_rankin_four_tuple_sum_le`.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
  Cambridge Stud. Adv. Math. 97, Cambridge Univ. Press, 2006,
  DOI: `10.1017/cbo9780511618314`.
* K. Soundararajan, *Moments of the Riemann zeta function*, Ann. of Math. **170** (2009),
  981--993, DOI: `10.4007/annals.2009.170.981`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Grad. Stud. Math. 163, Amer. Math. Soc., 2015, DOI: `10.1090/gsm/163`.
-/

public section

open Finset

namespace PaperLib.NumberTheory.Analytic

/-! ### Finite Euler Products over Factored Numbers -/

section FiniteEulerProduct

private lemma rpow_neg_lt_one_of_prime {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) :
    (p : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)

private lemma summable_and_hasSum_factoredNumbers_mul_rpow_neg (S : Finset ℕ) {g : ℕ → ℝ}
    (hg1 : g 1 = 1) (hgmul : ∀ m n : ℕ, g (m * n) = g m * g n)
    (hgbd : ∀ p : ℕ, p.Prime → |g p| ≤ 1) {s : ℝ} (hs : 0 < s) :
    Summable (fun m : Nat.factoredNumbers S ↦ ‖g m * (m : ℝ) ^ (-s)‖) ∧
      HasSum (fun m : Nat.factoredNumbers S ↦ g m * (m : ℝ) ^ (-s))
        (∏ p ∈ S with p.Prime, (1 - g p * (p : ℝ) ^ (-s))⁻¹) := by
  let f : ℕ → ℝ := fun n ↦ g n * (n : ℝ) ^ (-s)
  have hf1 : f 1 = 1 := by simp [f, hg1]
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun {m n} _ ↦ by
    simp only [f, hgmul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; ring
  have hfpow : ∀ {p : ℕ}, p.Prime → ∀ n : ℕ, f (p ^ n) = (g p * (p : ℝ) ^ (-s)) ^ n := by
    intro p hp n
    induction n with
    | zero => simp [f, hg1]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [f, hgmul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
  have habs_lt : ∀ {p : ℕ}, p.Prime → |g p * (p : ℝ) ^ (-s)| < 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp0 (-s))]
    calc |g p| * (p : ℝ) ^ (-s) ≤ 1 * (p : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (hgbd p hp) (Real.rpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ (-s) := one_mul _
      _ < 1 := rpow_neg_lt_one_of_prime hp hs
  have hprime_sum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖f (p ^ n)‖) := by
    intro p hp
    have hcongr : (fun n : ℕ ↦ ‖f (p ^ n)‖) = fun n : ℕ ↦ |g p * (p : ℝ) ^ (-s)| ^ n := by
      ext n; rw [hfpow hp, Real.norm_eq_abs, abs_pow]
    rw [hcongr]; exact summable_geometric_of_lt_one (abs_nonneg _) (habs_lt hp)
  obtain ⟨hsumm, hhas⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf1 hfmul hprime_sum S
  have hprod_eq : (∏ p ∈ S with p.Prime, ∑' n : ℕ, f (p ^ n)) =
      ∏ p ∈ S with p.Prime, (1 - g p * (p : ℝ) ^ (-s))⁻¹ := by
    refine prod_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := (mem_filter.mp hp).2
    rw [show (fun n : ℕ ↦ f (p ^ n)) = fun n : ℕ ↦ (g p * (p : ℝ) ^ (-s)) ^ n from
      funext (hfpow hpp), tsum_geometric_of_abs_lt_one (habs_lt hpp)]
  rw [hprod_eq] at hhas
  exact ⟨hsumm, hhas⟩

/-- For any finite set `S : Finset ℕ` and exponent `s > 0`, the Dirichlet series
`m ↦ (m : ℝ) ^ (-s)` over `S`-factored integers is summable. -/
theorem summable_factoredNumbers_rpow_neg (S : Finset ℕ) {s : ℝ} (hs : 0 < s) :
    Summable (fun m : Nat.factoredNumbers S ↦ (m : ℝ) ^ (-s)) := by
  have h := (summable_and_hasSum_factoredNumbers_mul_rpow_neg S (g := fun _ ↦ (1 : ℝ))
    rfl (fun _ _ ↦ by ring) (fun _ _ ↦ by simp) hs).2.summable
  simpa only [one_mul] using h

/-- For any finite set `S : Finset ℕ`, any completely multiplicative `g : ℕ → ℝ` with
`|g p| ≤ 1` on primes, and any `s > 0`, the series `m ↦ g m * (m : ℝ) ^ (-s)` over
`S`-factored integers is summable. -/
theorem summable_factoredNumbers_mul_rpow_neg (S : Finset ℕ) {g : ℕ → ℝ} (hg1 : g 1 = 1)
    (hgmul : ∀ m n : ℕ, g (m * n) = g m * g n) (hgbd : ∀ p : ℕ, p.Prime → |g p| ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    Summable (fun m : Nat.factoredNumbers S ↦ g m * (m : ℝ) ^ (-s)) :=
  (summable_and_hasSum_factoredNumbers_mul_rpow_neg S hg1 hgmul hgbd hs).2.summable

/-- Exact finite Euler-product identity over `(Nat.primesLE P)`-factored integers for a completely
multiplicative function `g : ℕ → ℝ` with `|g p| ≤ 1` on primes and any exponent `s > 0`. -/
theorem prod_primesLE_one_sub_mul_inv_eq_tsum_factoredNumbers (P : ℕ) {g : ℕ → ℝ}
    (hg1 : g 1 = 1) (hgmul : ∀ m n : ℕ, g (m * n) = g m * g n)
    (hgbd : ∀ p : ℕ, p.Prime → |g p| ≤ 1) {s : ℝ} (hs : 0 < s) :
    (∏ p ∈ Nat.primesLE P, (1 - g p * (p : ℝ) ^ (-s))⁻¹) =
      ∑' m : Nat.factoredNumbers (Nat.primesLE P), g m * (m : ℝ) ^ (-s) := by
  have h := (summable_and_hasSum_factoredNumbers_mul_rpow_neg
    (Nat.primesLE P) hg1 hgmul hgbd hs).2.tsum_eq
  rw [filter_true_of_mem fun _ hp ↦ Nat.prime_of_mem_primesLE hp] at h
  exact h.symm

end FiniteEulerProduct

/-! ### Elementary Zeta & Euler-Product Tail Bounds -/

section ElementaryZetaBounds

/-- For every `t > 0`, the shifted $p$-series `n ↦ (n + 1) ^ (-(1 + t))` is summable. -/
theorem summable_one_div_nat_add_one_rpow {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 + t))) := by
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 + t))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine ((summable_nat_add_iff 1).mpr h1).congr fun n ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg (n + 1))]

private lemma nat_add_one_rpow_le_telescoping {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(1 + t)) ≤
      t⁻¹ * ((k : ℝ) ^ (-t) - ((k + 1 : ℕ) : ℝ) ^ (-t)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set y : ℝ := ((k + 1 : ℕ) : ℝ)
  have hky : (k : ℝ) = y - 1 := by simp only [y, Nat.cast_add, Nat.cast_one]; ring
  set x : ℝ := y⁻¹
  have h1sub : 1 - x = (k : ℝ) / y := by simp only [x, hky]; field_simp
  have h1sub_pos : 0 < 1 - x := by rw [h1sub]; positivity
  have htx : t * x ≤ -t * Real.log (1 - x) := by
    have hlog : x ≤ -Real.log (1 - x) := by linarith [Real.log_le_sub_one_of_pos h1sub_pos]
    nlinarith
  have hexp_eq : Real.exp (-t * Real.log (1 - x)) = (y / (k : ℝ)) ^ t := by
    rw [Real.rpow_def_of_pos (div_pos hk1 hk0), h1sub, Real.log_div hk0.ne' hk1.ne',
      Real.log_div hk1.ne' hk0.ne']
    congr 1; ring
  have h1tx : 1 + t * x ≤ (y / (k : ℝ)) ^ t :=
    calc 1 + t * x ≤ Real.exp (t * x) := by linarith [Real.add_one_le_exp (t * x)]
      _ ≤ Real.exp (-t * Real.log (1 - x)) := Real.exp_le_exp.mpr htx
      _ = (y / (k : ℝ)) ^ t := hexp_eq
  have hmul := mul_le_mul_of_nonneg_left h1tx (Real.rpow_nonneg hk1.le (-t))
  have hrhs : y ^ (-t) * (y / (k : ℝ)) ^ t = (k : ℝ) ^ (-t) := by
    rw [Real.div_rpow hk1.le hk0.le, Real.rpow_neg hk1.le, Real.rpow_neg hk0.le]
    have hyt : y ^ t ≠ 0 := (Real.rpow_pos_of_pos hk1 t).ne'
    field_simp
  have hx_eq : y ^ (-t) * x = y ^ (-(1 + t)) := by
    rw [show x = y ^ (-1 : ℝ) by simp [x, Real.rpow_neg_one], ← Real.rpow_add hk1]
    congr 1; ring
  have hlhs : y ^ (-t) * (1 + t * x) = y ^ (-t) + t * y ^ (-(1 + t)) :=
    calc y ^ (-t) * (1 + t * x) = y ^ (-t) + t * (y ^ (-t) * x) := by ring
      _ = y ^ (-t) + t * y ^ (-(1 + t)) := by rw [hx_eq]
  rw [hlhs, hrhs] at hmul
  rw [mul_comm t⁻¹, ← div_eq_mul_inv, le_div_iff₀ ht]; linarith

/-- Elementary integral-comparison bound for the real Riemann zeta series: for every `t > 0`,
`∑' n : ℕ, (n + 1) ^ (-(1 + t)) ≤ 1 + t⁻¹`. -/
theorem tsum_one_div_nat_add_one_rpow_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + t))) ≤ 1 + t⁻¹ := by
  refine (summable_one_div_nat_add_one_rpow ht).tsum_le_of_sum_range_le fun N ↦ ?_
  cases N with
  | zero => rw [range_zero, sum_empty]; positivity
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-(1 + t)) = 1 := by simp
    rw [h0]
    have hsum :
        (∑ k ∈ range M, ((k + 1 + 1 : ℕ) : ℝ) ^ (-(1 + t))) ≤
          t⁻¹ * ∑ k ∈ range M, (((k + 1 : ℕ) : ℝ) ^ (-t) - ((k + 1 + 1 : ℕ) : ℝ) ^ (-t)) := by
      rw [mul_sum]
      exact sum_le_sum fun k _ ↦ nat_add_one_rpow_le_telescoping ht (Nat.succ_pos k)
    have htele :
        (∑ k ∈ range M, (((k + 1 : ℕ) : ℝ) ^ (-t) - ((k + 1 + 1 : ℕ) : ℝ) ^ (-t))) =
          1 - ((M + 1 : ℕ) : ℝ) ^ (-t) := by
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-t)) M
    have hpos : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
    rw [htele] at hsum; nlinarith

/-- For every prime cutoff `P : ℕ` and `t > 0`, the finite zeta Euler product at `1 + t` is at most
`1 + t⁻¹`. -/
theorem prod_primesLE_one_sub_inv_rpow_inv_le (P : ℕ) {t : ℝ} (ht : 0 < t) :
    (∏ p ∈ Nat.primesLE P, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹) ≤ 1 + t⁻¹ := by
  have heuler := prod_primesLE_one_sub_mul_inv_eq_tsum_factoredNumbers P
    (g := fun _ ↦ (1 : ℝ)) rfl (fun _ _ ↦ by ring) (fun _ _ ↦ by simp) (by linarith : 0 < 1 + t)
  simp only [one_mul] at heuler; rw [heuler]
  let ι : Nat.factoredNumbers (Nat.primesLE P) → ℕ := fun m ↦ (m : ℕ) - 1
  have hinj : Function.Injective ι := fun m₁ m₂ h ↦ by
    ext
    have h1 : 1 ≤ (m₁ : ℕ) := Nat.pos_of_ne_zero m₁.2.1
    have h2 : 1 ≤ (m₂ : ℕ) := Nat.pos_of_ne_zero m₂.2.1
    dsimp [ι] at h; omega
  have hle :
      (∑' m : Nat.factoredNumbers (Nat.primesLE P), (m : ℝ) ^ (-(1 + t))) ≤
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + t)) :=
    (summable_factoredNumbers_rpow_neg (Nat.primesLE P) (by linarith)).tsum_le_tsum_of_inj ι hinj
      (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun m ↦ by simp only [ι, Nat.sub_add_cancel (Nat.pos_of_ne_zero m.2.1)]; exact le_rfl)
      (summable_one_div_nat_add_one_rpow ht)
  exact hle.trans (tsum_one_div_nat_add_one_rpow_le ht)

/-- For every prime cutoff `P : ℕ`, predicate `Q : ℕ → Prop`, `t > 0`, and `k : ℕ`, the `k`-th
power of the subproduct of the Euler product at `1 + t` over primes `p ≤ P` satisfying `Q p` is
at most `(1 + t⁻¹) ^ k`. -/
theorem prod_primesLE_filter_one_sub_inv_rpow_inv_pow_le (P : ℕ) (Q : ℕ → Prop)
    [DecidablePred Q] {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∏ p ∈ (Nat.primesLE P).filter Q, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹ ^ k) ≤ (1 + t⁻¹) ^ k := by
  rw [Finset.prod_pow]
  have h1le : ∀ p ∈ Nat.primesLE P, (1 : ℝ) ≤ (1 - (p : ℝ) ^ (-(1 + t)))⁻¹ := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlt : (p : ℝ) ^ (-(1 + t)) < 1 := rpow_neg_lt_one_of_prime hpp (by linarith)
    have hpos : 0 < (p : ℝ) ^ (-(1 + t)) := Real.rpow_pos_of_pos (by exact_mod_cast hpp.pos) _
    exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hprod_le :
      (∏ p ∈ (Nat.primesLE P).filter Q, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹) ≤
        ∏ p ∈ Nat.primesLE P, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹ :=
    prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
      (fun p hp ↦ zero_le_one.trans (h1le p (mem_of_mem_filter p hp)))
      (fun p hp _ ↦ h1le p hp)
  have hnonneg :
      0 ≤ ∏ p ∈ (Nat.primesLE P).filter Q, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹ :=
    prod_nonneg fun p hp ↦ zero_le_one.trans (h1le p (mem_of_mem_filter p hp))
  exact pow_le_pow_left₀ hnonneg (hprod_le.trans (prod_primesLE_one_sub_inv_rpow_inv_le P ht)) k

end ElementaryZetaBounds

/-! ### Smooth Prime-Ratio Cancellation & Log-Power Decay -/

section SmoothPrimeRatioAndDecay

private lemma inv_sqrt_two_le_three_fourths : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [inv_le_comm₀ hsq (by norm_num)]
  have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma prime_ratio_le_exp {p : ℕ} (hp : p.Prime) {s₁ s₂ : ℝ} (hs₁ : 1 / 2 ≤ s₁)
    (hs : s₁ ≤ s₂) :
    (1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁)) ≤
      Real.exp (4 * (s₂ - s₁) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ))) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  set a : ℝ := (p : ℝ) ^ (-s₂)
  set b : ℝ := (p : ℝ) ^ (-s₁)
  have hb_le : b ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hsqrt_eq : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (p : ℝ))⁻¹ := by
    rw [Real.rpow_neg hp0.le, Real.sqrt_eq_rpow]
  have h2_le : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [hsqrt_eq]
    exact (inv_anti₀ (Real.sqrt_pos.mpr two_pos) (Real.sqrt_le_sqrt hp2)).trans
      inv_sqrt_two_le_three_fourths
  have h1mb : 1 / 4 ≤ 1 - b := by linarith
  have h1mb_pos : 0 < 1 - b := by linarith
  have ha_le : a ≤ b := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have ha_eq : a = b * (p : ℝ) ^ (-(s₂ - s₁)) := by
    simp only [a, b, ← Real.rpow_add hp0]; congr 1; ring
  have h1sub_pow : 1 - (p : ℝ) ^ (-(s₂ - s₁)) ≤ (s₂ - s₁) * Real.log (p : ℝ) := by
    rw [Real.rpow_def_of_pos hp0]
    linarith [Real.add_one_le_exp (Real.log (p : ℝ) * (-(s₂ - s₁)))]
  have hbma : b - a ≤ (s₂ - s₁) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) :=
    calc b - a = b * (1 - (p : ℝ) ^ (-(s₂ - s₁))) := by rw [ha_eq]; ring
      _ ≤ (Real.sqrt (p : ℝ))⁻¹ * ((s₂ - s₁) * Real.log (p : ℝ)) :=
          mul_le_mul (by rwa [← hsqrt_eq]) h1sub_pow
            (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (s₂ - s₁) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by ring
  have hdiv_le : (b - a) / (1 - b) ≤ 4 * (s₂ - s₁) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) :=
    calc (b - a) / (1 - b)
        ≤ (b - a) / (1 / 4) := div_le_div_of_nonneg_left (by linarith) (by norm_num) h1mb
      _ = 4 * (b - a) := by ring
      _ ≤ 4 * (s₂ - s₁) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by linarith
  have hratio_eq : (1 - a) / (1 - b) = 1 + (b - a) / (1 - b) := by
    have : 1 - b ≠ 0 := h1mb_pos.ne'; field_simp; ring
  calc (1 - a) / (1 - b) = 1 + (b - a) / (1 - b) := hratio_eq
    _ ≤ Real.exp ((b - a) / (1 - b)) := by linarith [Real.add_one_le_exp ((b - a) / (1 - b))]
    _ ≤ Real.exp (4 * (s₂ - s₁) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ))) :=
        Real.exp_le_exp.mpr hdiv_le

/-- Smooth prime-ratio bound: for all `y ≥ 1` and real exponents `1 / 2 ≤ s₁ ≤ s₂`,
`∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - p ^ (-s₂)) / (1 - p ^ (-s₁)) ≤ exp (16 * (s₂ - s₁) * √y)`. -/
theorem prod_primesLE_one_sub_rpow_div_le {y s₁ s₂ : ℝ} (hy : 1 ≤ y) (hs₁ : 1 / 2 ≤ s₁)
    (hs : s₁ ≤ s₂) :
    (∏ p ∈ Nat.primesLE ⌊y⌋₊,
      (1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁))) ≤
      Real.exp (16 * (s₂ - s₁) * Real.sqrt y) := by
  have hnonneg : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      0 ≤ (1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁)) := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
    have hlt1 : (p : ℝ) ^ (-s₁) < 1 := rpow_neg_lt_one_of_prime hpp (by linarith)
    have hle : (p : ℝ) ^ (-s₂) ≤ (p : ℝ) ^ (-s₁) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  calc (∏ p ∈ Nat.primesLE ⌊y⌋₊,
          (1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁)))
      ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
          Real.exp (4 * (s₂ - s₁) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ))) :=
        prod_le_prod₀ hnonneg fun p hp ↦ prime_ratio_le_exp (Nat.prime_of_mem_primesLE hp) hs₁ hs
    _ = Real.exp (4 * (s₂ - s₁) *
          ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) := by
        rw [← Real.exp_sum, ← mul_sum]
    _ ≤ Real.exp (16 * (s₂ - s₁) * Real.sqrt y) := by
        apply Real.exp_le_exp.mpr
        have hsum := EulerProduct.sum_primesLE_log_div_sqrt_le hy
        have hcoeff : 0 ≤ 4 * (s₂ - s₁) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hsum hcoeff]

/-- Smooth prime-ratio `k`-th power bound: for all `y ≥ 1`, `1 / 2 ≤ s₁ ≤ s₂`, and `k : ℕ`,
`∏ p ∈ Nat.primesLE ⌊y⌋₊, ((1 - p ^ (-s₂)) / (1 - p ^ (-s₁))) ^ k ≤
exp (16 * k * (s₂ - s₁) * √y)`. -/
theorem prod_primesLE_one_sub_rpow_div_pow_le {y s₁ s₂ : ℝ} (hy : 1 ≤ y) (hs₁ : 1 / 2 ≤ s₁)
    (hs : s₁ ≤ s₂) (k : ℕ) :
    (∏ p ∈ Nat.primesLE ⌊y⌋₊,
      ((1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁))) ^ k) ≤
      Real.exp (16 * (k : ℝ) * (s₂ - s₁) * Real.sqrt y) := by
  have hnonneg : 0 ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
      (1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁)) := by
    refine prod_nonneg fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlt1 : (p : ℝ) ^ (-s₁) < 1 := rpow_neg_lt_one_of_prime hpp (by linarith)
    have hle : (p : ℝ) ^ (-s₂) ≤ (p : ℝ) ^ (-s₁) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  rw [Finset.prod_pow]
  calc (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁))) ^ k
      ≤ (Real.exp (16 * (s₂ - s₁) * Real.sqrt y)) ^ k :=
        pow_le_pow_left₀ hnonneg (prod_primesLE_one_sub_rpow_div_le hy hs₁ hs) k
    _ = Real.exp ((k : ℝ) * (16 * (s₂ - s₁) * Real.sqrt y)) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp (16 * (k : ℝ) * (s₂ - s₁) * Real.sqrt y) := by ring_nf

/-- Logarithmic-power decay bound: for every `k : ℕ`, `x ≥ exp (exp 1)`, and `t > 0` with
`t ≥ 2 * k * log (log x) / log x`, one has `x ^ (-t) * (1 + t⁻¹) ^ k ≤ (log x) ^ (-(k : ℝ))`. -/
theorem rpow_neg_mul_one_add_inv_pow_le (k : ℕ) {x t : ℝ} (hx : Real.exp (Real.exp 1) ≤ x)
    (ht0 : 0 < t) (ht : 2 * (k : ℝ) * Real.log (Real.log x) / Real.log x ≤ t) :
    x ^ (-t) * (1 + t⁻¹) ^ k ≤ (Real.log x) ^ (-(k : ℝ)) := by
  have he1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (Real.exp_pos 1).le).trans hx
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  have hlogx_ge : Real.exp 1 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans_le hlogx_ge
  have hloglogx_ge : 1 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hlogx_ge
  cases k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, neg_zero, Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (neg_nonpos.mpr ht0.le)
  | succ m =>
    set k : ℕ := m + 1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos m
    have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) * Real.log (Real.log x) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) * Real.log (Real.log x) :=
        one_le_mul_of_one_le_of_one_le hk1 hloglogx_ge
      linarith
    have ht_ge : 2 / Real.log x ≤ t :=
      (div_le_div_of_nonneg_right h2k hlogx_pos.le).trans ht
    have ht_pos : 0 < t := (div_pos two_pos hlogx_pos).trans_le ht_ge
    have htinv_le : t⁻¹ ≤ Real.log x / 2 := by
      rw [← inv_div]; exact inv_anti₀ (div_pos (by norm_num) hlogx_pos) ht_ge
    have hpowk : (1 + t⁻¹) ^ k ≤ (Real.log x) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    have hxt_le : x ^ (-t) ≤ (Real.log x) ^ (-(2 * (k : ℝ))) := by
      rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hlogx_pos]
      apply Real.exp_le_exp.mpr
      have hmul : 2 * (k : ℝ) * Real.log (Real.log x) ≤ t * Real.log x :=
        (div_le_iff₀ hlogx_pos).mp ht
      linarith
    calc x ^ (-t) * (1 + t⁻¹) ^ k
        ≤ (Real.log x) ^ (-(2 * (k : ℝ))) * (Real.log x) ^ (k : ℝ) :=
          mul_le_mul hxt_le hpowk (by positivity) (Real.rpow_nonneg hlogx_pos.le _)
      _ = (Real.log x) ^ (-(2 * (k : ℝ)) + (k : ℝ)) := (Real.rpow_add hlogx_pos _ _).symm
      _ = (Real.log x) ^ (-(k : ℝ)) := by congr 1; ring

end SmoothPrimeRatioAndDecay

/-! ### Deterministic Prime Log-Euler Product Approximation -/

section PrimeLogEulerProduct

private lemma abs_neg_log_one_sub_sub_linear_quad_le {u : ℝ} (hu : |u| < 1) :
    |-Real.log (1 - u) - u - (1 / 2) * u ^ 2| ≤ |u| ^ 3 / (3 * (1 - |u|)) := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - (1 / 2) * t ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ t : ℝ, t < 1 → HasDerivAt g (t ^ 2 / (1 - t)) t := by
    intro t ht
    have h1mt : 0 < 1 - t := sub_pos.mpr ht
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) t := by
      simpa [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hlog : HasDerivAt (fun v : ℝ ↦ -Real.log (1 - v)) (-((-1) / (1 - t))) t :=
      (hlin.log h1mt.ne').neg
    have hpoly : HasDerivAt (fun v : ℝ ↦ v + (1 / 2) * v ^ 2) (1 + t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      have hp' : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) t t := by
        convert hp using 1; ring
      exact (hasDerivAt_id t).fun_add hp'
    convert hlog.fun_sub hpoly using 1
    · ext v; simp [g]; ring
    · field_simp [h1mt.ne']; ring
  have hg_mono : ∀ a b : ℝ, a ≤ b → b < 1 → g a ≤ g b := by
    intro a b hab hb
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    · intro t ht
      exact (hg_deriv t (ht.2.trans_lt hb)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t (ht.2.trans hb)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t (ht.2.trans hb)).deriv]
      exact div_nonneg (sq_nonneg t) (sub_pos.mpr (ht.2.trans hb)).le
  have hub : |u| < 1 := hu
  obtain ⟨hu_gt, hu_lt⟩ := abs_lt.mp hub
  by_cases hu0 : 0 ≤ u
  · have hg_ge : 0 ≤ g u := hg0 ▸ hg_mono 0 u hu0 hu_lt
    let φ : ℝ → ℝ := fun t ↦ t ^ 3 / (3 * (1 - u)) - g t
    have hφ0 : φ 0 = 0 := by simp [φ, hg0]
    have h1mu : 0 < 1 - u := sub_pos.mpr hu_lt
    have hφ_deriv : ∀ t : ℝ, t < 1 →
        HasDerivAt φ (t ^ 2 / (1 - u) - t ^ 2 / (1 - t)) t := by
      intro t ht
      have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 3 / (3 * (1 - u))) (t ^ 2 / (1 - u)) t := by
        have hd := (hasDerivAt_pow 3 t).div_const (3 * (1 - u))
        convert hd using 1; field_simp; ring
      exact hpow.fun_sub (hg_deriv t ht)
    have hφ_mono : φ 0 ≤ φ u := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
          ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      · intro t ht
        exact (hφ_deriv t (ht.2.trans_lt hu_lt)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφ_deriv t (ht.2.trans hu_lt)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t (ht.2.trans hu_lt)).deriv]
        have h1mt : 0 < 1 - t := sub_pos.mpr (ht.2.trans hu_lt)
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg t) h1mu (by linarith [ht.2]))
    have hgu_le : g u ≤ u ^ 3 / (3 * (1 - u)) := by
      rw [hφ0] at hφ_mono; dsimp [φ] at hφ_mono; linarith
    change |g u| ≤ |u| ^ 3 / (3 * (1 - |u|))
    rw [abs_of_nonneg hg_ge, abs_of_nonneg hu0]
    exact hgu_le
  · have hu_le : u ≤ 0 := le_of_not_ge hu0
    have hg_le : g u ≤ 0 := hg0 ▸ hg_mono u 0 hu_le one_pos
    let ψ : ℝ → ℝ := fun t ↦ g t - t ^ 3 / 3
    have hψ0 : ψ 0 = 0 := by simp [ψ, hg0]
    have hψ_deriv : ∀ t : ℝ, t < 1 → HasDerivAt ψ (t ^ 2 / (1 - t) - t ^ 2) t := by
      intro t ht
      have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 3 / 3) (t ^ 2) t := by
        have hd := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
        convert hd using 1; ring
      exact (hg_deriv t ht).fun_sub hpow
    have hψ_anti : ψ 0 ≤ ψ u := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
          ⟨le_rfl, hu_le⟩ ⟨hu_le, le_rfl⟩ hu_le
      · intro t ht
        exact (hψ_deriv t (ht.2.trans_lt one_pos)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hψ_deriv t (ht.2.trans one_pos)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hψ_deriv t (ht.2.trans one_pos)).deriv]
        have h1mt : 0 < 1 - t := sub_pos.mpr (ht.2.trans one_pos)
        have ht_le : t ≤ 0 := ht.2.le
        have hdiff : t ^ 2 / (1 - t) - t ^ 2 = t ^ 3 / (1 - t) := by
          field_simp [h1mt.ne']; ring
        rw [hdiff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) h1mt.le
    have hgu_ge : u ^ 3 / 3 ≤ g u := by
      rw [hψ0] at hψ_anti; dsimp [ψ] at hψ_anti; linarith
    change |g u| ≤ |u| ^ 3 / (3 * (1 - |u|))
    rw [abs_of_nonpos hg_le, abs_of_nonpos hu_le]
    have hneg_cube : -u ^ 3 = (-u) ^ 3 := by ring
    have h1mu : 0 < 1 - (-u) := sub_pos.mpr (by linarith)
    have h3_le : (-u) ^ 3 / 3 ≤ (-u) ^ 3 / (3 * (1 - (-u))) := by
      refine div_le_div_of_nonneg_left (pow_nonneg (by linarith) 3) (by positivity) ?_
      nlinarith [neg_nonneg.mpr hu_le]
    linarith

/-- Deterministic prime log-Euler product approximation: for any function `f : ℕ → ℝ` with
`|f p| ≤ 1` for all primes `p`, any prime cutoff `P : ℕ`, and any `s > 1 / 3`, there exists an
error term `E : ℝ` with `|E| ≤ (1 + (3 * s - 1)⁻¹) / (3 * (1 - 2 ^ (-s)))` such that
`∏ p ∈ Nat.primesLE P, (1 - f p * p ^ (-s))⁻¹ = exp (∑ p, f p * p ^ (-s) +
(1 / 2) * ∑ p, (f p) ^ 2 * p ^ (-(2 * s)) + E)`. -/
theorem exists_abs_le_prod_primesLE_one_sub_inv_eq_exp {f : ℕ → ℝ}
    (hf : ∀ p : ℕ, p.Prime → |f p| ≤ 1) (P : ℕ) {s : ℝ} (hs : 1 / 3 < s) :
    ∃ E : ℝ, |E| ≤ (1 + (3 * s - 1)⁻¹) / (3 * (1 - (2 : ℝ) ^ (-s))) ∧
      (∏ p ∈ Nat.primesLE P, (1 - f p * (p : ℝ) ^ (-s))⁻¹) =
        Real.exp ((∑ p ∈ Nat.primesLE P, f p * (p : ℝ) ^ (-s)) +
          (1 / 2) * (∑ p ∈ Nat.primesLE P, (f p) ^ 2 * (p : ℝ) ^ (-(2 * s))) + E) := by
  have hs0 : 0 < s := by linarith
  have hs3 : 0 < 3 * s - 1 := by linarith
  have h2s_lt : (2 : ℝ) ^ (-s) < 1 := rpow_neg_lt_one_of_prime Nat.prime_two hs0
  have h1m2s : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.mpr h2s_lt
  let u : ℕ → ℝ := fun p ↦ f p * (p : ℝ) ^ (-s)
  let E : ℝ := ∑ p ∈ Nat.primesLE P, (-Real.log (1 - u p) - u p - (1 / 2) * (u p) ^ 2)
  have hu_bound : ∀ p ∈ Nat.primesLE P, |u p| ≤ (2 : ℝ) ^ (-s) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    simp only [u, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp0 _)]
    calc |f p| * (p : ℝ) ^ (-s) ≤ 1 * (p : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (hf p hpp) (Real.rpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ (-s) := one_mul _
      _ ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos two_pos hp2 (by linarith)
  have hup_sq : ∀ p ∈ Nat.primesLE P, (u p) ^ 2 = (f p) ^ 2 * (p : ℝ) ^ (-(2 * s)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    dsimp only [u]; rw [mul_pow, sq ((p : ℝ) ^ (-s)), ← Real.rpow_add hp0]; congr 2; ring
  refine ⟨E, ?_, ?_⟩
  · have hterm_le : ∀ p ∈ Nat.primesLE P,
        |-Real.log (1 - u p) - u p - (1 / 2) * (u p) ^ 2| ≤
          (1 / (3 * (1 - (2 : ℝ) ^ (-s)))) * (p : ℝ) ^ (-(1 + (3 * s - 1))) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hub : |u p| ≤ (2 : ℝ) ^ (-s) := hu_bound p hp
      have hu_le_ps : |u p| ≤ (p : ℝ) ^ (-s) := by
        simp only [u, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp0 _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) (hf p hpp)
      have hu3 : |u p| ^ 3 ≤ (p : ℝ) ^ (-(1 + (3 * s - 1))) :=
        calc |u p| ^ 3
            ≤ ((p : ℝ) ^ (-s)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_le_ps 3
          _ = (p : ℝ) ^ (-s * (3 : ℕ)) := (Real.rpow_mul_natCast hp0.le _ 3).symm
          _ = (p : ℝ) ^ (-(1 + (3 * s - 1))) := by congr 1; push_cast; ring
      calc |-Real.log (1 - u p) - u p - (1 / 2) * (u p) ^ 2|
          ≤ |u p| ^ 3 / (3 * (1 - |u p|)) := abs_neg_log_one_sub_sub_linear_quad_le (by linarith)
        _ ≤ |u p| ^ 3 / (3 * (1 - (2 : ℝ) ^ (-s))) :=
            div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3) (by positivity)
              (by linarith)
        _ = (1 / (3 * (1 - (2 : ℝ) ^ (-s)))) * |u p| ^ 3 := by ring
        _ ≤ (1 / (3 * (1 - (2 : ℝ) ^ (-s)))) * (p : ℝ) ^ (-(1 + (3 * s - 1))) :=
            mul_le_mul_of_nonneg_left hu3 (by positivity)
    have hsum_le :
        (∑ p ∈ Nat.primesLE P, (p : ℝ) ^ (-(1 + (3 * s - 1)))) ≤
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + (3 * s - 1))) := by
      let S : Finset ℕ := (Nat.primesLE P).image (fun p ↦ p - 1)
      have heq : (∑ p ∈ Nat.primesLE P, (p : ℝ) ^ (-(1 + (3 * s - 1)))) =
          ∑ n ∈ S, ((n + 1 : ℕ) : ℝ) ^ (-(1 + (3 * s - 1))) := by
        rw [Finset.sum_image]
        · exact sum_congr rfl fun p hp ↦ by
            rw [Nat.sub_add_cancel (Nat.prime_of_mem_primesLE hp).one_le]
        · intro a ha b hb hab; dsimp only at hab
          have ha1 : 1 ≤ a := (Nat.prime_of_mem_primesLE ha).one_le
          have hb1 : 1 ≤ b := (Nat.prime_of_mem_primesLE hb).one_le
          omega
      rw [heq]
      exact (summable_one_div_nat_add_one_rpow hs3).sum_le_tsum S
        (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hzeta := tsum_one_div_nat_add_one_rpow_le hs3
    calc |E| ≤ ∑ p ∈ Nat.primesLE P, |-Real.log (1 - u p) - u p - (1 / 2) * (u p) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (3 * (1 - (2 : ℝ) ^ (-s)))) *
            ∑ p ∈ Nat.primesLE P, (p : ℝ) ^ (-(1 + (3 * s - 1))) := by
          rw [mul_sum]; exact sum_le_sum hterm_le
      _ ≤ (1 / (3 * (1 - (2 : ℝ) ^ (-s)))) * (1 + (3 * s - 1)⁻¹) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hzeta) (by positivity)
      _ = (1 + (3 * s - 1)⁻¹) / (3 * (1 - (2 : ℝ) ^ (-s))) := by ring
  · have hsum_eq :
        (∑ p ∈ Nat.primesLE P, f p * (p : ℝ) ^ (-s)) +
          (1 / 2) * (∑ p ∈ Nat.primesLE P, (f p) ^ 2 * (p : ℝ) ^ (-(2 * s))) + E =
          ∑ p ∈ Nat.primesLE P, (-Real.log (1 - u p)) := by
      have hsq_sum : (∑ p ∈ Nat.primesLE P, (f p) ^ 2 * (p : ℝ) ^ (-(2 * s))) =
          ∑ p ∈ Nat.primesLE P, (u p) ^ 2 := sum_congr rfl fun p hp ↦ (hup_sq p hp).symm
      rw [hsq_sum, mul_sum]; simp only [E, u, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, Real.exp_sum]
    refine prod_congr rfl fun p hp ↦ ?_
    have hpos : 0 < 1 - u p := by linarith [(abs_le.mp (hu_bound p hp)).2]
    rw [Real.exp_neg, Real.exp_log hpos]

end PrimeLogEulerProduct

/-! ### Divisor-Function & Smooth-Number Rankin Second-Moment Bounds -/

section RankinSecondMoment

private lemma hasSum_mul_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    HasSum (fun x : ι × κ ↦ f x.1 * g x.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf0 hg0)

private lemma hasSum_mul_of_norm {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hfn : Summable fun i ↦ ‖f i‖)
    (hgn : Summable fun j ↦ ‖g j‖) :
    HasSum (fun x : ι × κ ↦ f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hfn hgn)

private lemma hasSum_geom_pair {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun e : ℕ × ℕ ↦ z ^ e.1 * z ^ e.2) ((1 - z)⁻¹ * (1 - z)⁻¹) :=
  hasSum_mul_nonneg (hasSum_geometric_of_lt_one hz0 hz1) (hasSum_geometric_of_lt_one hz0 hz1)
    (fun _ ↦ pow_nonneg hz0 _) (fun _ ↦ pow_nonneg hz0 _)

private lemma hasSum_neg_geom_pair {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun e : ℕ × ℕ ↦ (-z) ^ e.1 * (-z) ^ e.2) ((1 - -z)⁻¹ * (1 - -z)⁻¹) := by
  have hnz : |-z| < 1 := by rwa [abs_neg, abs_of_nonneg hz0]
  have h2 := hasSum_geometric_of_abs_lt_one hnz
  have h2n : Summable (fun n : ℕ ↦ ‖(-z) ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg hz0] using
      summable_geometric_of_lt_one hz0 hz1
  exact hasSum_mul_of_norm h2 h2 h2n h2n

private lemma hasSum_even_pair_geom {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun e : ℕ × ℕ ↦ if Even (e.1 + e.2) then z ^ (e.1 + e.2) else 0)
      ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) := by
  have hcomb := ((hasSum_geom_pair hz0 hz1).add (hasSum_neg_geom_pair hz0 hz1)).mul_left (1 / 2 : ℝ)
  have hfun : (fun e : ℕ × ℕ ↦ (1 / 2 : ℝ) * (z ^ e.1 * z ^ e.2 + (-z) ^ e.1 * (-z) ^ e.2)) =
      fun e : ℕ × ℕ ↦ if Even (e.1 + e.2) then z ^ (e.1 + e.2) else 0 := by
    ext ⟨a, b⟩
    have hpow : (-z) ^ a * (-z) ^ b = (-1 : ℝ) ^ (a + b) * z ^ (a + b) := by
      rw [← pow_add, neg_eq_neg_one_mul, mul_pow]
    rw [← pow_add, hpow]
    by_cases he : Even (a + b)
    · rw [ite_eq_left he, he.neg_one_pow]; ring
    · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
  have hval : (1 / 2 : ℝ) * ((1 - z)⁻¹ * (1 - z)⁻¹ + (1 - -z)⁻¹ * (1 - -z)⁻¹) =
      (1 + z ^ 2) / (1 - z ^ 2) ^ 2 := by
    have h1mz : 1 - z ≠ 0 := by linarith
    have h1pz : 1 + z ≠ 0 := by linarith
    have h1mz2 : 1 - z ^ 2 ≠ 0 := by nlinarith
    rw [sub_neg_eq_add]; field_simp; ring
  rwa [hfun, hval] at hcomb

private lemma one_add_le_inv_one_sub {w : ℝ} (hw1 : w < 1) : 1 + w ≤ (1 - w)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg w]

private lemma one_add_sq_div_sq_le_inv_cube {w : ℝ} (hw1 : w < 1) :
    (1 + w) / (1 - w) ^ 2 ≤ (1 - w)⁻¹ ^ 3 :=
  calc (1 + w) / (1 - w) ^ 2 = (1 + w) * (1 - w)⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ (1 - w)⁻¹ * (1 - w)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (one_add_le_inv_one_sub hw1) (by positivity)
    _ = (1 - w)⁻¹ ^ 3 := by ring

private lemma hasSum_even_four_tuple_geom {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum
      (fun e : (ℕ × ℕ) × (Bool × Bool) ↦
        if Even (e.1.1 + e.1.2 + e.2.1.toNat + e.2.2.toNat) then
          z ^ (e.1.1 + e.1.2 + e.2.1.toNat + e.2.2.toNat)
        else 0)
      ((1 + 6 * z ^ 2 + z ^ 4) / (1 - z ^ 2) ^ 2) := by
  have hp1 := hasSum_geom_pair hz0 hz1
  have hp2 := hasSum_neg_geom_pair hz0 hz1
  have hb1 : HasSum (fun b : Bool × Bool ↦ z ^ b.1.toNat * z ^ b.2.toNat) ((1 + z) ^ 2) := by
    have h := hasSum_fintype (fun b : Bool × Bool ↦ z ^ b.1.toNat * z ^ b.2.toNat)
    have hsum : (∑ b : Bool × Bool, z ^ b.1.toNat * z ^ b.2.toNat) = (1 + z) ^ 2 := by
      simp [Fintype.sum_prod_type]; ring
    rwa [hsum] at h
  have hb2 : HasSum (fun b : Bool × Bool ↦ (-z) ^ b.1.toNat * (-z) ^ b.2.toNat) ((1 - z) ^ 2) := by
    have h := hasSum_fintype (fun b : Bool × Bool ↦ (-z) ^ b.1.toNat * (-z) ^ b.2.toNat)
    have hsum : (∑ b : Bool × Bool, (-z) ^ b.1.toNat * (-z) ^ b.2.toNat) = (1 - z) ^ 2 := by
      simp [Fintype.sum_prod_type]; ring
    rwa [hsum] at h
  have hfull1 := hasSum_mul_nonneg hp1 hb1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h2n : Summable (fun e : ℕ × ℕ ↦ ‖(-z) ^ e.1 * (-z) ^ e.2‖) := by
    have hn : (fun e : ℕ × ℕ ↦ ‖(-z) ^ e.1 * (-z) ^ e.2‖) = fun e ↦ z ^ e.1 * z ^ e.2 := by
      ext e; simp [Real.norm_eq_abs, abs_of_nonneg hz0]
    rw [hn]; exact hp1.summable
  have hfull2 := hasSum_mul_of_norm hp2 hb2 h2n hb2.summable.norm
  have hcomb := (hfull1.add hfull2).mul_left (1 / 2 : ℝ)
  have hfun :
      (fun e : (ℕ × ℕ) × (Bool × Bool) ↦
        (1 / 2 : ℝ) *
          ((z ^ e.1.1 * z ^ e.1.2) * (z ^ e.2.1.toNat * z ^ e.2.2.toNat) +
            ((-z) ^ e.1.1 * (-z) ^ e.1.2) * ((-z) ^ e.2.1.toNat * (-z) ^ e.2.2.toNat))) =
      fun e : (ℕ × ℕ) × (Bool × Bool) ↦
        if Even (e.1.1 + e.1.2 + e.2.1.toNat + e.2.2.toNat) then
          z ^ (e.1.1 + e.1.2 + e.2.1.toNat + e.2.2.toNat)
        else 0 := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have hp_pos : (z ^ a * z ^ b) * (z ^ c.toNat * z ^ d.toNat) =
        z ^ (a + b + c.toNat + d.toNat) := by simp only [pow_add]; ring
    have hp_neg : ((-z) ^ a * (-z) ^ b) * ((-z) ^ c.toNat * (-z) ^ d.toNat) =
        (-1 : ℝ) ^ (a + b + c.toNat + d.toNat) * z ^ (a + b + c.toNat + d.toNat) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← add_assoc, neg_eq_neg_one_mul, mul_pow]
    rw [hp_pos, hp_neg]
    by_cases he : Even (a + b + c.toNat + d.toNat)
    · rw [ite_eq_left he, he.neg_one_pow]; ring
    · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
  have hval :
      (1 / 2 : ℝ) *
        (((1 - z)⁻¹ * (1 - z)⁻¹) * (1 + z) ^ 2 + ((1 - -z)⁻¹ * (1 - -z)⁻¹) * (1 - z) ^ 2) =
      (1 + 6 * z ^ 2 + z ^ 4) / (1 - z ^ 2) ^ 2 := by
    have h1mz : 1 - z ≠ 0 := by linarith
    have h1pz : 1 + z ≠ 0 := by linarith
    have h1mz2 : 1 - z ^ 2 ≠ 0 := by nlinarith
    rw [sub_neg_eq_add]; field_simp; ring
  rwa [hfun, hval] at hcomb

private lemma one_add_six_add_sq_div_sq_le_inv_pow_eight {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (1 + 6 * w + w ^ 2) / (1 - w) ^ 2 ≤ (1 - w)⁻¹ ^ 8 := by
  have hpoly : 1 + 6 * w + w ^ 2 ≤ (1 + w) ^ 6 := by
    have hdiff : (1 + w) ^ 6 - (1 + 6 * w + w ^ 2) =
        14 * w ^ 2 + 20 * w ^ 3 + 15 * w ^ 4 + 6 * w ^ 5 + w ^ 6 := by ring
    have hnn : 0 ≤ 14 * w ^ 2 + 20 * w ^ 3 + 15 * w ^ 4 + 6 * w ^ 5 + w ^ 6 := by positivity
    linarith
  have hpow6 : 1 + 6 * w + w ^ 2 ≤ (1 - w)⁻¹ ^ 6 :=
    hpoly.trans (pow_le_pow_left₀ (by linarith) (one_add_le_inv_one_sub hw1) 6)
  calc (1 + 6 * w + w ^ 2) / (1 - w) ^ 2
      = (1 + 6 * w + w ^ 2) * (1 - w)⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ (1 - w)⁻¹ ^ 6 * (1 - w)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hpow6 (by positivity)
    _ = (1 - w)⁻¹ ^ 8 := by ring

private lemma rpow_neg_prime_pow_mul {p : ℕ} (e m : ℕ) (s : ℝ) :
    ((p ^ e * m : ℕ) : ℝ) ^ (-s) = ((p : ℝ) ^ (-s)) ^ e * (m : ℝ) ^ (-s) := by
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
    ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg p),
    mul_comm (e : ℝ) (-s), Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]

private lemma rankin_rpow_split_le {x s δ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) {m : ℕ}
    (hm : x ^ 2 ≤ (m : ℝ)) :
    (m : ℝ) ^ (-s) ≤ x ^ (-(2 * δ)) * (m : ℝ) ^ (-(s - δ)) := by
  have hx0 : 0 < x := by linarith
  have hm0 : 0 < (m : ℝ) := (sq_pos_of_pos hx0).trans_le hm
  have hsplit : (m : ℝ) ^ (-s) = (m : ℝ) ^ (-δ) * (m : ℝ) ^ (-(s - δ)) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  have hrankin : (m : ℝ) ^ (-δ) ≤ x ^ (-(2 * δ)) :=
    calc (m : ℝ) ^ (-δ) ≤ (x ^ 2) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx0) hm (by linarith)
      _ = x ^ (-(2 * δ)) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hrankin (Real.rpow_nonneg hm0.le _)

private lemma prod_primesLE_filter_sq_mul_inv_sq_le (P : ℕ) {y s₁ s₂ : ℝ} (hy : 1 ≤ y)
    (hs₁ : 1 / 2 ≤ s₁) (hs : s₁ ≤ s₂) :
    (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y),
        (1 - (p : ℝ) ^ (-s₂)) ^ 2) *
      (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y),
        (1 - (p : ℝ) ^ (-s₁))⁻¹ ^ 2) ≤ Real.exp (32 * (s₂ - s₁) * Real.sqrt y) := by
  let S₁ : Finset ℕ := (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)
  have hS1_sub : S₁ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    obtain ⟨hp_le, hpy⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpy, Nat.prime_of_mem_primesLE hp_le⟩
  have hratio_ge_one : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      (1 : ℝ) ≤ ((1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁))) ^ 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlt : (p : ℝ) ^ (-s₁) < 1 := rpow_neg_lt_one_of_prime hpp (by linarith)
    have hle : (p : ℝ) ^ (-s₂) ≤ (p : ℝ) ^ (-s₁) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith)
    have h1 : 1 ≤ (1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁)) :=
      (one_le_div (by linarith)).mpr (by linarith)
    nlinarith
  rw [← prod_mul_distrib]
  have hrew : (∏ p ∈ S₁,
      (1 - (p : ℝ) ^ (-s₂)) ^ 2 * (1 - (p : ℝ) ^ (-s₁))⁻¹ ^ 2) =
      ∏ p ∈ S₁, ((1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁))) ^ 2 :=
    prod_congr rfl fun _ _ ↦ by rw [div_pow, inv_pow]; ring
  rw [hrew]
  calc (∏ p ∈ S₁, ((1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁))) ^ 2)
      ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, ((1 - (p : ℝ) ^ (-s₂)) / (1 - (p : ℝ) ^ (-s₁))) ^ 2 :=
        prod_le_prod_of_subset_of_one_le₀ hS1_sub (fun _ _ ↦ sq_nonneg _)
          fun p hp _ ↦ hratio_ge_one p hp
    _ ≤ Real.exp (16 * (2 : ℕ) * (s₂ - s₁) * Real.sqrt y) :=
        prod_primesLE_one_sub_rpow_div_pow_le hy hs₁ hs 2
    _ = Real.exp (32 * (s₂ - s₁) * Real.sqrt y) := by norm_num

private lemma factorization_mul_prime_pow_of_not_mem {T : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hpT : p ∉ T) (e : ℕ) {m : ℕ} (hm : m ∈ Nat.factoredNumbers T) :
    (p ^ e * m).factorization p = e ∧
      ∀ q ∈ T, (p ^ e * m).factorization q = m.factorization q := by
  have hpm : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp (hp.factoredNumbers_coprime hpT hm)
  have hfac : (p ^ e * m).factorization = Finsupp.single p e + m.factorization := by
    rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm.1, hp.factorization_pow]
  refine ⟨?_, ?_⟩
  · rw [hfac, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  · intro q hq
    have hqp : q ≠ p := fun h ↦ hpT (h ▸ hq)
    rw [hfac, Finsupp.add_apply, Finsupp.single_eq_of_ne hqp, zero_add]

private noncomputable def rankinPairTerm (T : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (s : ℝ)
    (n : Nat.factoredNumbers T × Nat.factoredNumbers T) : ℝ :=
  if ∀ p ∈ T.filter Q, Even (((n.1 : ℕ) * (n.2 : ℕ)).factorization p) then
    (((n.1 : ℕ) * (n.2 : ℕ) : ℕ) : ℝ) ^ (-s)
  else 0

private lemma rankinPairTerm_nonneg (T : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (s : ℝ) (n) :
    0 ≤ rankinPairTerm T Q s n := by
  unfold rankinPairTerm; split_ifs <;> positivity

private noncomputable def rankinPairProd (T : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (s : ℝ) :
    ℝ :=
  (∏ p ∈ T.filter (fun p ↦ ¬ Q p), (1 - (p : ℝ) ^ (-s))⁻¹ ^ 2) *
    (∏ p ∈ T.filter Q, (1 + (p : ℝ) ^ (-(2 * s))) / (1 - (p : ℝ) ^ (-(2 * s))) ^ 2)

private lemma hasSum_rankin_pair_unrestricted (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (Q : ℕ → Prop) [DecidablePred Q] {s : ℝ} (hs : 0 < s) :
    HasSum (rankinPairTerm T Q s) (rankinPairProd T Q s) := by
  induction T using Finset.induction with
  | empty =>
    let eUnit : Unit ≃ Nat.factoredNumbers ∅ × Nat.factoredNumbers ∅ :=
      { toFun := fun _ ↦ (⟨1, by simp⟩, ⟨1, by simp⟩), invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          rw [Nat.factoredNumbers_empty, Set.mem_singleton_iff] at ha hb
          ext <;> simp [ha, hb] }
    rw [← eUnit.hasSum_iff]
    have h1 := hasSum_fintype (fun _ : Unit ↦ (1 : ℝ))
    simp only [Fintype.sum_unique] at h1
    have hfn : (rankinPairTerm ∅ Q s ∘ eUnit) = fun _ : Unit ↦ (1 : ℝ) := by
      ext; simp [rankinPairTerm, eUnit]
    have hrhs : rankinPairProd ∅ Q s = 1 := by simp [rankinPairProd]
    rw [hfn, hrhs]; exact h1
  | @insert p T hpT ih =>
    have hpp : p.Prime := hT p (mem_insert_self p T)
    have hih := ih fun q hq ↦ hT q (mem_insert_of_mem hq)
    let eF := Nat.equivProdNatFactoredNumbers hpp hpT
    let eEquiv := (Equiv.prodProdProdComm ℕ ℕ (Nat.factoredNumbers T)
      (Nat.factoredNumbers T)).trans (Equiv.prodCongr eF eF)
    rw [← eEquiv.hasSum_iff]
    set z : ℝ := (p : ℝ) ^ (-s)
    have hz0 : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg p) (-s)
    have hz1 : z < 1 := rpow_neg_lt_one_of_prime hpp hs
    have hz2 : z ^ 2 = (p : ℝ) ^ (-(2 * s)) := by
      simp only [z, sq, ← Real.rpow_add (by exact_mod_cast hpp.pos : (0 : ℝ) < (p : ℝ))]
      congr 1; ring
    have hcomp : (rankinPairTerm (insert p T) Q s ∘ eEquiv) = fun x ↦
        (if (Q p → Even (x.1.1 + x.1.2)) then z ^ (x.1.1 + x.1.2) else 0) *
          rankinPairTerm T Q s x.2 := by
      ext ⟨⟨e₁, e₂⟩, ⟨m₁, m₂⟩⟩
      simp only [Function.comp_apply, rankinPairTerm]
      change (if ∀ q ∈ (insert p T).filter Q,
            Even (((p ^ e₁ * (m₁ : ℕ)) * (p ^ e₂ * (m₂ : ℕ))).factorization q) then
          (((p ^ e₁ * (m₁ : ℕ)) * (p ^ e₂ * (m₂ : ℕ)) : ℕ) : ℝ) ^ (-s) else 0) = _
      rw [show (p ^ e₁ * (m₁ : ℕ)) * (p ^ e₂ * (m₂ : ℕ)) = p ^ (e₁ + e₂) * ((m₁ : ℕ) * (m₂ : ℕ))
        by rw [pow_add]; ring]
      obtain ⟨hfp, hfT⟩ := factorization_mul_prime_pow_of_not_mem hpp hpT (e₁ + e₂)
        (Nat.mul_mem_factoredNumbers m₁.2 m₂.2)
      have hcond :
          (∀ q ∈ (insert p T).filter Q,
            Even ((p ^ (e₁ + e₂) * ((m₁ : ℕ) * (m₂ : ℕ))).factorization q)) ↔
          (Q p → Even (e₁ + e₂)) ∧
            ∀ q ∈ T.filter Q, Even (((m₁ : ℕ) * (m₂ : ℕ)).factorization q) := by
        refine ⟨fun h ↦ ⟨fun hQp ↦ hfp ▸ h p (mem_filter.mpr ⟨mem_insert_self p T, hQp⟩),
          fun q hq ↦ hfT q (mem_of_mem_filter q hq) ▸
            h q (mem_filter.mpr ⟨mem_insert_of_mem (mem_of_mem_filter q hq),
              (mem_filter.mp hq).2⟩)⟩, ?_⟩
        rintro ⟨hp_ev, hT_ev⟩ q hq
        obtain ⟨hq_ins, hQq⟩ := mem_filter.mp hq
        rcases mem_insert.mp hq_ins with rfl | hqT
        · rw [hfp]; exact hp_ev hQq
        · rw [hfT q hqT]; exact hT_ev q (mem_filter.mpr ⟨hqT, hQq⟩)
      by_cases h1 : Q p → Even (e₁ + e₂) <;>
        by_cases h2 : ∀ q ∈ T.filter Q, Even (((m₁ : ℕ) * (m₂ : ℕ)).factorization q)
      · rw [ite_eq_left (hcond.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
          rpow_neg_prime_pow_mul]
      · rw [ite_eq_right (fun h ↦ h2 (hcond.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun h ↦ h1 (hcond.mp h).1), ite_eq_right h1, ite_eq_left h2, zero_mul]
      · rw [ite_eq_right (fun h ↦ h1 (hcond.mp h).1), ite_eq_right h1, ite_eq_right h2, zero_mul]
    rw [hcomp]
    by_cases hQp : Q p
    · have hloc : HasSum (fun e : ℕ × ℕ ↦ if (Q p → Even (e.1 + e.2)) then z ^ (e.1 + e.2) else 0)
          ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) := by simpa [hQp] using hasSum_even_pair_geom hz0 hz1
      have hrhs : rankinPairProd (insert p T) Q s =
          ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) * rankinPairProd T Q s := by
        have hnm : p ∉ T.filter Q := mt (mem_of_mem_filter p) hpT
        simp only [rankinPairProd, filter_insert, ite_eq_right (not_not.mpr hQp), ite_eq_left hQp,
          prod_insert hnm, ← hz2]; ring
      rw [hrhs]
      exact hasSum_mul_nonneg hloc hih (fun _ ↦ by split_ifs <;> positivity)
        (rankinPairTerm_nonneg T Q s)
    · have hloc : HasSum (fun e : ℕ × ℕ ↦ if (Q p → Even (e.1 + e.2)) then z ^ (e.1 + e.2) else 0)
          ((1 - z)⁻¹ ^ 2) := by
        have h := hasSum_geom_pair hz0 hz1
        have hfn : (fun e : ℕ × ℕ ↦ z ^ e.1 * z ^ e.2) =
            fun e : ℕ × ℕ ↦ if (Q p → Even (e.1 + e.2)) then z ^ (e.1 + e.2) else 0 := by
          ext ⟨a, b⟩; simp [hQp, pow_add]
        rwa [hfn, ← sq] at h
      have hrhs : rankinPairProd (insert p T) Q s = (1 - z)⁻¹ ^ 2 * rankinPairProd T Q s := by
        have hnm : p ∉ T.filter (fun q ↦ ¬ Q q) := mt (mem_of_mem_filter p) hpT
        simp only [rankinPairProd, filter_insert, ite_eq_left hQp, ite_eq_right hQp,
          prod_insert hnm]; ring
      rw [hrhs]
      exact hasSum_mul_nonneg hloc hih (fun _ ↦ by split_ifs <;> positivity)
        (rankinPairTerm_nonneg T Q s)

/-- Summability of the Rankin parity-constrained smooth pair sum over
`Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P)` for any `s > 0`. -/
theorem summable_rankin_pair_sum (P : ℕ) (y x : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable
      (fun n : Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P) ↦
        if x < (n.1 : ℝ) ∧ x < (n.2 : ℝ) ∧
            ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
              Even (((n.1 : ℕ) * (n.2 : ℕ)).factorization p) then
          (((n.1 : ℕ) * (n.2 : ℕ) : ℕ) : ℝ) ^ (-s)
        else 0) := by
  have hs0 := summable_factoredNumbers_rpow_neg (Nat.primesLE P) hs
  have hprod := hs0.mul_of_nonneg hs0 (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine hprod.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ ?_
  split_ifs
  · rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · positivity

/-- Rankin divisor-Euler-product bound over parity-constrained pairs of `(Nat.primesLE P)`-factored
integers exceeding `x ≥ 1`, with Rankin shift `δ ≥ 0` satisfying `0 < s - δ`. -/
theorem rankin_pair_sum_le_prod_primesLE (P : ℕ) (y : ℝ) {x s δ : ℝ} (hx : 1 ≤ x)
    (hδ : 0 ≤ δ) (hsδ : 0 < s - δ) :
    (∑' n : Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P),
      if x < (n.1 : ℝ) ∧ x < (n.2 : ℝ) ∧
          ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
            Even (((n.1 : ℕ) * (n.2 : ℕ)).factorization p) then
        (((n.1 : ℕ) * (n.2 : ℕ) : ℕ) : ℝ) ^ (-s)
      else 0) ≤
      x ^ (-(2 * δ)) *
        (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y),
          (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2) *
        (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
          (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 3) := by
  have hhas := (hasSum_rankin_pair_unrestricted (Nat.primesLE P)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) (fun p : ℕ ↦ y < (p : ℝ)) hsδ).mul_left
    (x ^ (-(2 * δ)))
  have hx0 : 0 < x := by linarith
  have hpt : ∀ n : Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P),
      (if x < (n.1 : ℝ) ∧ x < (n.2 : ℝ) ∧
          ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
            Even (((n.1 : ℕ) * (n.2 : ℕ)).factorization p) then
        (((n.1 : ℕ) * (n.2 : ℕ) : ℕ) : ℝ) ^ (-s)
      else 0) ≤
      x ^ (-(2 * δ)) * rankinPairTerm (Nat.primesLE P) (fun p : ℕ ↦ y < (p : ℝ)) (s - δ) n := by
    intro n
    by_cases hcond : x < (n.1 : ℝ) ∧ x < (n.2 : ℝ) ∧
        ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
          Even (((n.1 : ℕ) * (n.2 : ℕ)).factorization p)
    · obtain ⟨hn1, hn2, hev⟩ := hcond
      rw [ite_eq_left ⟨hn1, hn2, hev⟩]; unfold rankinPairTerm; rw [ite_eq_left hev]
      refine rankin_rpow_split_le hx hδ ?_
      rw [Nat.cast_mul, sq]; exact (mul_lt_mul'' hn1 hn2 hx0.le hx0.le).le
    · rw [ite_eq_right hcond]
      exact mul_nonneg (Real.rpow_nonneg hx0.le _) (rankinPairTerm_nonneg _ _ _ n)
  have htsum_le := (summable_rankin_pair_sum P y x (by linarith : 0 < s)).tsum_le_tsum hpt
    hhas.summable
  rw [hhas.tsum_eq] at htsum_le
  unfold rankinPairProd at htsum_le
  have hnot_lt : (Nat.primesLE P).filter (fun p : ℕ ↦ ¬ y < (p : ℝ)) =
      (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y) := by ext p; simp [not_lt]
  rw [hnot_lt, ← mul_assoc] at htsum_le
  refine htsum_le.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_nonneg hx0.le _)
    (prod_nonneg fun _ _ ↦ sq_nonneg _)))
  refine prod_le_prod₀ (fun _ _ ↦ div_nonneg (by positivity) (sq_nonneg _)) fun p hp ↦ ?_
  exact one_add_sq_div_sq_le_inv_cube
    (rpow_neg_lt_one_of_prime (Nat.prime_of_mem_primesLE (mem_of_mem_filter p hp)) (by linarith))

private lemma prod_one_sub_rpow_inv_pow_nonneg (P : ℕ) (y : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 ≤ ∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
      (1 - (p : ℝ) ^ (-s))⁻¹ ^ k :=
  prod_nonneg fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primesLE (mem_of_mem_filter p hp)
    have hlt := rpow_neg_lt_one_of_prime hpp hs
    exact pow_nonneg (inv_nonneg.mpr (by linarith)) k

/-- Uniform Rankin second-moment bound for parity-constrained pairs of `(Nat.primesLE P)`-factored
integers weighted by the smooth prime Euler factor `∏_{p ≤ y} (1 - p ^ (-s)) ^ 2`. -/
theorem prod_primesLE_sq_mul_rankin_pair_sum_le (P : ℕ) {y x s δ : ℝ} (hy : 1 ≤ y) (hx : 1 ≤ x)
    (hδ : 0 ≤ δ) (hsδ : 1 / 2 < s - δ) :
    (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y),
        (1 - (p : ℝ) ^ (-s)) ^ 2) *
      (∑' n : Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P),
        if x < (n.1 : ℝ) ∧ x < (n.2 : ℝ) ∧
            ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
              Even (((n.1 : ℕ) * (n.2 : ℕ)).factorization p) then
          (((n.1 : ℕ) * (n.2 : ℕ) : ℕ) : ℝ) ^ (-s)
        else 0) ≤
      Real.exp (32 * δ * Real.sqrt y) * x ^ (-(2 * δ)) * (1 + (2 * (s - δ) - 1)⁻¹) ^ 3 := by
  let S₁ : Finset ℕ := (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)
  let S₂ : Finset ℕ := (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))
  have hS1 : (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) *
      (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2) ≤ Real.exp (32 * δ * Real.sqrt y) := by
    have h := prod_primesLE_filter_sq_mul_inv_sq_le P (s₁ := s - δ) (s₂ := s) hy (by linarith)
      (by linarith)
    rwa [sub_sub_cancel] at h
  have ht' : 0 < 2 * (s - δ) - 1 := by linarith
  have hS2_le : (∏ p ∈ S₂, (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 3) ≤
      (1 + (2 * (s - δ) - 1)⁻¹) ^ 3 := by
    have hrew : (2 * (s - δ)) = 1 + (2 * (s - δ) - 1) := by ring
    simpa only [← hrew] using
      prod_primesLE_filter_one_sub_inv_rpow_inv_pow_le P (fun p : ℕ ↦ y < (p : ℝ)) ht' 3
  have hxt_nn : 0 ≤ x ^ (-(2 * δ)) := Real.rpow_nonneg (by linarith) _
  calc (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) * _
      ≤ (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) *
          (x ^ (-(2 * δ)) * (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2) *
            (∏ p ∈ S₂, (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (rankin_pair_sum_le_prod_primesLE P y hx hδ (by linarith))
          (prod_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ((∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) *
          (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2)) *
          x ^ (-(2 * δ)) * (∏ p ∈ S₂, (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 3) := by ring
    _ ≤ Real.exp (32 * δ * Real.sqrt y) * x ^ (-(2 * δ)) * (1 + (2 * (s - δ) - 1)⁻¹) ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hS1 hxt_nn) hS2_le
          (prod_one_sub_rpow_inv_pow_nonneg P y (by linarith) 3)
          (mul_nonneg (Real.exp_pos _).le hxt_nn)

private def powersetInsertEquiv {S : Finset ℕ} {p : ℕ} (hpS : p ∉ S) :
    Bool × S.powerset ≃ (insert p S).powerset where
  toFun := fun ⟨b, ⟨d, hd⟩⟩ ↦
    if b then ⟨insert p d, mem_powerset.mpr (insert_subset_insert p (mem_powerset.mp hd))⟩
    else ⟨d, mem_powerset.mpr ((mem_powerset.mp hd).trans (subset_insert p S))⟩
  invFun := fun ⟨d, hd⟩ ↦
    (decide (p ∈ d), ⟨d.erase p, mem_powerset.mpr fun q hq ↦
      (mem_insert.mp (mem_powerset.mp hd (mem_of_mem_erase hq))).resolve_left (ne_of_mem_erase hq)⟩)
  left_inv := by
    rintro ⟨b, ⟨d, hd⟩⟩
    have hpd : p ∉ d := fun h ↦ hpS (mem_powerset.mp hd h)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false hpd, Prod.mk.injEq,
        Subtype.mk.injEq, true_and]; exact erase_eq_of_notMem hpd
    · simp only [↓reduceIte, mem_insert_self, decide_true, Prod.mk.injEq, Subtype.mk.injEq,
        true_and]; exact erase_insert hpd
  right_inv := by
    rintro ⟨d, hd⟩
    by_cases hpd : p ∈ d
    · simp only [decide_eq_true hpd, ↓reduceIte, Subtype.mk.injEq]; exact insert_erase hpd
    · simp only [decide_eq_false hpd, Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq]
      exact erase_eq_of_notMem hpd

private lemma prod_powersetInsertEquiv_val {S : Finset ℕ} {p : ℕ} (hpS : p ∉ S)
    (b : Bool) (d : S.powerset) :
    (∏ q ∈ (powersetInsertEquiv hpS (b, d) : Finset ℕ), q) =
      p ^ b.toNat * ∏ q ∈ (d : Finset ℕ), q := by
  have hpd : p ∉ (d : Finset ℕ) := fun h ↦ hpS (mem_powerset.mp d.2 h)
  cases b <;> simp [powersetInsertEquiv, prod_insert hpd]

private lemma prod_mem_factoredNumbers_of_powerset {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (d : S.powerset) : (∏ q ∈ (d : Finset ℕ), q) ∈ Nat.factoredNumbers S := by
  refine Nat.mem_factoredNumbers'.mpr fun r hr hdvd ↦ ?_
  obtain ⟨q, hqd, hrq⟩ := hr.prime.exists_mem_finset_dvd hdvd
  have hqS : q ∈ S := mem_powerset.mp d.2 hqd
  exact (Nat.prime_dvd_prime_iff_eq hr (hS q hqS)).mp hrq ▸ hqS

private noncomputable def rankinFourTerm (T : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (s : ℝ)
    (x : (Nat.factoredNumbers T × Nat.factoredNumbers T) ×
      ((T.filter Q).powerset × (T.filter Q).powerset)) : ℝ :=
  if ∀ p ∈ T.filter Q,
      Even ((((x.1.1 : ℕ) * (x.1.2 : ℕ)) *
        ((∏ q ∈ (x.2.1 : Finset ℕ), q) * (∏ q ∈ (x.2.2 : Finset ℕ), q))).factorization p) then
    ((((x.1.1 : ℕ) * (x.1.2 : ℕ)) *
      ((∏ q ∈ (x.2.1 : Finset ℕ), q) * (∏ q ∈ (x.2.2 : Finset ℕ), q)) : ℕ) : ℝ) ^ (-s)
  else 0

private noncomputable def rankinFourProd (T : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (s : ℝ) :
    ℝ :=
  (∏ p ∈ T.filter (fun p ↦ ¬ Q p), (1 - (p : ℝ) ^ (-s))⁻¹ ^ 2) *
    (∏ p ∈ T.filter Q,
      (1 + 6 * (p : ℝ) ^ (-(2 * s)) + ((p : ℝ) ^ (-(2 * s))) ^ 2) /
        (1 - (p : ℝ) ^ (-(2 * s))) ^ 2)

private lemma rankinFourTerm_nonneg (T : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (s : ℝ) (x) :
    0 ≤ rankinFourTerm T Q s x := by
  unfold rankinFourTerm; split_ifs <;> positivity

private lemma four_tuple_prod_mem_factoredNumbers {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime)
    (Q : ℕ → Prop) [DecidablePred Q] (m₁ m₂ : Nat.factoredNumbers T)
    (d₁ d₂ : (T.filter Q).powerset) :
    (m₁ : ℕ) * (m₂ : ℕ) * ((∏ r ∈ (d₁ : Finset ℕ), r) * (∏ r ∈ (d₂ : Finset ℕ), r)) ∈
      Nat.factoredNumbers T :=
  Nat.mul_mem_factoredNumbers (Nat.mul_mem_factoredNumbers m₁.2 m₂.2)
    (Nat.mul_mem_factoredNumbers
      (Nat.factoredNumbers_mono (filter_subset Q T)
        (prod_mem_factoredNumbers_of_powerset (fun q hq ↦ hT q (mem_of_mem_filter q hq)) d₁))
      (Nat.factoredNumbers_mono (filter_subset Q T)
        (prod_mem_factoredNumbers_of_powerset (fun q hq ↦ hT q (mem_of_mem_filter q hq)) d₂)))

private lemma hasSum_rankin_four_tuple_step_pos {T : Finset ℕ} {p : ℕ} (hpp : p.Prime)
    (hpT : p ∉ T) (hT' : ∀ q ∈ T, q.Prime) (Q : ℕ → Prop) [DecidablePred Q] (hQp : Q p)
    {s : ℝ} (hs : 0 < s) (hih : HasSum (rankinFourTerm T Q s) (rankinFourProd T Q s)) :
    HasSum (rankinFourTerm (insert p T) Q s) (rankinFourProd (insert p T) Q s) := by
  set z : ℝ := (p : ℝ) ^ (-s)
  have hz0 : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg p) (-s)
  have hz1 : z < 1 := rpow_neg_lt_one_of_prime hpp hs
  have hz2 : z ^ 2 = (p : ℝ) ^ (-(2 * s)) := by
    simp only [z, sq, ← Real.rpow_add (by exact_mod_cast hpp.pos : (0 : ℝ) < (p : ℝ))]
    congr 1; ring
  have hfilt_ins : (insert p T).filter Q = insert p (T.filter Q) := by
    rw [filter_insert, ite_eq_left hQp]
  have hpTQ : p ∉ T.filter Q := mt (mem_of_mem_filter p) hpT
  let eF := Nat.equivProdNatFactoredNumbers hpp hpT
  let eFN := (Equiv.prodProdProdComm ℕ ℕ (Nat.factoredNumbers T) (Nat.factoredNumbers T)).trans
    (Equiv.prodCongr eF eF)
  let eP : Bool × (T.filter Q).powerset ≃ ((insert p T).filter Q).powerset :=
    (powersetInsertEquiv hpTQ).trans (Equiv.subtypeEquivRight fun _ ↦ by simp [hfilt_ins])
  let ePN := (Equiv.prodProdProdComm Bool Bool (T.filter Q).powerset (T.filter Q).powerset).trans
    (Equiv.prodCongr eP eP)
  let eAll := (Equiv.prodProdProdComm (ℕ × ℕ) (Bool × Bool) _ _).trans (Equiv.prodCongr eFN ePN)
  rw [← eAll.hasSum_iff]
  have hcomp : (rankinFourTerm (insert p T) Q s ∘ eAll) = fun x ↦
      (if Even (x.1.1.1 + x.1.1.2 + x.1.2.1.toNat + x.1.2.2.toNat) then
        z ^ (x.1.1.1 + x.1.1.2 + x.1.2.1.toNat + x.1.2.2.toNat) else 0) *
      rankinFourTerm T Q s x.2 := by
    ext ⟨⟨⟨e₁, e₂⟩, ⟨b₁, b₂⟩⟩, ⟨⟨m₁, m₂⟩, ⟨d₁, d₂⟩⟩⟩
    simp only [Function.comp_apply, rankinFourTerm]
    have hd1 :
        (∏ r ∈ ((eAll (((e₁, e₂), (b₁, b₂)), ((m₁, m₂), (d₁, d₂)))).2.1 : Finset ℕ), r) =
          p ^ b₁.toNat * ∏ r ∈ (d₁ : Finset ℕ), r := prod_powersetInsertEquiv_val hpTQ b₁ d₁
    have hd2 :
        (∏ r ∈ ((eAll (((e₁, e₂), (b₁, b₂)), ((m₁, m₂), (d₁, d₂)))).2.2 : Finset ℕ), r) =
          p ^ b₂.toNat * ∏ r ∈ (d₂ : Finset ℕ), r := prod_powersetInsertEquiv_val hpTQ b₂ d₂
    have hv1 :
        ((eAll (((e₁, e₂), (b₁, b₂)), ((m₁, m₂), (d₁, d₂)))).1.1 : ℕ) = p ^ e₁ * (m₁ : ℕ) := rfl
    have hv2 :
        ((eAll (((e₁, e₂), (b₁, b₂)), ((m₁, m₂), (d₁, d₂)))).1.2 : ℕ) = p ^ e₂ * (m₂ : ℕ) := rfl
    rw [hv1, hv2, hd1, hd2]
    set D₁ : ℕ := ∏ r ∈ (d₁ : Finset ℕ), r
    set D₂ : ℕ := ∏ r ∈ (d₂ : Finset ℕ), r
    have hM_mem := four_tuple_prod_mem_factoredNumbers hT' Q m₁ m₂ d₁ d₂
    have hprod_eq :
        (p ^ e₁ * (m₁ : ℕ)) * (p ^ e₂ * (m₂ : ℕ)) * (p ^ b₁.toNat * D₁ * (p ^ b₂.toNat * D₂)) =
          p ^ (e₁ + e₂ + b₁.toNat + b₂.toNat) * ((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂)) := by
      simp only [pow_add]; ring
    rw [hprod_eq]
    obtain ⟨hfp, hfT⟩ := factorization_mul_prime_pow_of_not_mem hpp hpT
      (e₁ + e₂ + b₁.toNat + b₂.toNat) hM_mem
    have hcond :
        (∀ q ∈ (insert p T).filter Q,
          Even ((p ^ (e₁ + e₂ + b₁.toNat + b₂.toNat) *
            ((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂))).factorization q)) ↔
        Even (e₁ + e₂ + b₁.toNat + b₂.toNat) ∧
          ∀ q ∈ T.filter Q, Even (((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂)).factorization q) := by
      rw [hfilt_ins]
      refine ⟨fun h ↦ ⟨hfp ▸ h p (mem_insert_self p _), fun q hq ↦
        hfT q (mem_of_mem_filter q hq) ▸ h q (mem_insert_of_mem hq)⟩, ?_⟩
      rintro ⟨h1, h2⟩ q hq
      rcases mem_insert.mp hq with rfl | hqT
      · rwa [hfp]
      · rw [hfT q (mem_of_mem_filter q hqT)]; exact h2 q hqT
    by_cases h1 : Even (e₁ + e₂ + b₁.toNat + b₂.toNat) <;>
      by_cases h2 : ∀ q ∈ T.filter Q, Even (((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂)).factorization q)
    · rw [ite_eq_left (hcond.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        rpow_neg_prime_pow_mul]
    · rw [ite_eq_right (fun h ↦ h2 (hcond.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (fun h ↦ h1 (hcond.mp h).1), ite_eq_right h1, ite_eq_left h2, zero_mul]
    · rw [ite_eq_right (fun h ↦ h1 (hcond.mp h).1), ite_eq_right h1, ite_eq_right h2, zero_mul]
  rw [hcomp]
  have hrhs : rankinFourProd (insert p T) Q s =
      ((1 + 6 * z ^ 2 + z ^ 4) / (1 - z ^ 2) ^ 2) * rankinFourProd T Q s := by
    simp only [rankinFourProd, filter_insert, ite_eq_right (not_not.mpr hQp), ite_eq_left hQp,
      prod_insert hpTQ, ← hz2]
    ring
  rw [hrhs]
  exact hasSum_mul_nonneg (hasSum_even_four_tuple_geom hz0 hz1) hih
    (fun _ ↦ by split_ifs <;> positivity) (rankinFourTerm_nonneg T Q s)

private lemma hasSum_rankin_four_tuple_step_neg {T : Finset ℕ} {p : ℕ} (hpp : p.Prime)
    (hpT : p ∉ T) (hT' : ∀ q ∈ T, q.Prime) (Q : ℕ → Prop) [DecidablePred Q] (hQp : ¬ Q p)
    {s : ℝ} (hs : 0 < s) (hih : HasSum (rankinFourTerm T Q s) (rankinFourProd T Q s)) :
    HasSum (rankinFourTerm (insert p T) Q s) (rankinFourProd (insert p T) Q s) := by
  set z : ℝ := (p : ℝ) ^ (-s)
  have hz0 : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg p) (-s)
  have hz1 : z < 1 := rpow_neg_lt_one_of_prime hpp hs
  have hfilt_eq : (insert p T).filter Q = T.filter Q := by rw [filter_insert, ite_eq_right hQp]
  let eF := Nat.equivProdNatFactoredNumbers hpp hpT
  let eFN := (Equiv.prodProdProdComm ℕ ℕ (Nat.factoredNumbers T) (Nat.factoredNumbers T)).trans
    (Equiv.prodCongr eF eF)
  let eSub : (T.filter Q).powerset ≃ ((insert p T).filter Q).powerset :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [hfilt_eq]
  let eAll := (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr eFN (Equiv.prodCongr eSub eSub))
  rw [← eAll.hasSum_iff]
  have hcomp : (rankinFourTerm (insert p T) Q s ∘ eAll) =
      fun x ↦ (z ^ x.1.1 * z ^ x.1.2) * rankinFourTerm T Q s x.2 := by
    ext ⟨⟨e₁, e₂⟩, ⟨⟨m₁, m₂⟩, ⟨d₁, d₂⟩⟩⟩
    simp only [Function.comp_apply, rankinFourTerm]
    change (if ∀ q ∈ (insert p T).filter Q,
          Even (((p ^ e₁ * (m₁ : ℕ)) * (p ^ e₂ * (m₂ : ℕ)) *
            ((∏ r ∈ (d₁ : Finset ℕ), r) * (∏ r ∈ (d₂ : Finset ℕ), r))).factorization q) then
        (((p ^ e₁ * (m₁ : ℕ)) * (p ^ e₂ * (m₂ : ℕ)) *
          ((∏ r ∈ (d₁ : Finset ℕ), r) * (∏ r ∈ (d₂ : Finset ℕ), r)) : ℕ) : ℝ) ^ (-s)
      else 0) = _
    set D₁ : ℕ := ∏ r ∈ (d₁ : Finset ℕ), r
    set D₂ : ℕ := ∏ r ∈ (d₂ : Finset ℕ), r
    have hM_mem := four_tuple_prod_mem_factoredNumbers hT' Q m₁ m₂ d₁ d₂
    have hprod_eq : (p ^ e₁ * (m₁ : ℕ)) * (p ^ e₂ * (m₂ : ℕ)) * (D₁ * D₂) =
        p ^ (e₁ + e₂) * ((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂)) := by rw [pow_add]; ring
    rw [hprod_eq]
    obtain ⟨_, hfT⟩ := factorization_mul_prime_pow_of_not_mem hpp hpT (e₁ + e₂) hM_mem
    have hcond :
        (∀ q ∈ (insert p T).filter Q,
          Even ((p ^ (e₁ + e₂) * ((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂))).factorization q)) ↔
        ∀ q ∈ T.filter Q, Even (((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂)).factorization q) := by
      rw [hfilt_eq]
      exact forall₂_congr fun q hq ↦ by rw [hfT q (mem_of_mem_filter q hq)]
    by_cases h2 : ∀ q ∈ T.filter Q, Even (((m₁ : ℕ) * (m₂ : ℕ) * (D₁ * D₂)).factorization q)
    · rw [ite_eq_left (hcond.mpr h2), ite_eq_left h2, rpow_neg_prime_pow_mul, pow_add]
    · rw [ite_eq_right (fun h ↦ h2 (hcond.mp h)), ite_eq_right h2, mul_zero]
  rw [hcomp]
  have hloc : HasSum (fun e : ℕ × ℕ ↦ z ^ e.1 * z ^ e.2) ((1 - z)⁻¹ ^ 2) := by
    simpa [sq] using hasSum_geom_pair hz0 hz1
  have hrhs : rankinFourProd (insert p T) Q s = (1 - z)⁻¹ ^ 2 * rankinFourProd T Q s := by
    have hpTnot : p ∉ T.filter (fun q ↦ ¬ Q q) := mt (mem_of_mem_filter p) hpT
    simp only [rankinFourProd, filter_insert, ite_eq_left hQp, ite_eq_right hQp,
      prod_insert hpTnot]
    ring
  rw [hrhs]
  exact hasSum_mul_nonneg hloc hih (fun _ ↦ by positivity) (rankinFourTerm_nonneg T Q s)

private lemma hasSum_rankin_four_tuple_unrestricted (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (Q : ℕ → Prop) [DecidablePred Q] {s : ℝ} (hs : 0 < s) :
    HasSum (rankinFourTerm T Q s) (rankinFourProd T Q s) := by
  induction T using Finset.induction with
  | empty =>
    let eUnit : Unit ≃ (Nat.factoredNumbers ∅ × Nat.factoredNumbers ∅) ×
        (((∅ : Finset ℕ).filter Q).powerset × ((∅ : Finset ℕ).filter Q).powerset) :=
      { toFun := fun _ ↦ ((⟨1, by simp⟩, ⟨1, by simp⟩), (⟨∅, by simp⟩, ⟨∅, by simp⟩))
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨c, hc⟩, ⟨d, hd⟩⟩⟩
          rw [Nat.factoredNumbers_empty, Set.mem_singleton_iff] at ha hb
          rw [filter_empty, mem_powerset, subset_empty] at hc hd
          ext <;> simp [ha, hb, hc, hd] }
    rw [← eUnit.hasSum_iff]
    have h1 := hasSum_fintype (fun _ : Unit ↦ (1 : ℝ))
    simp only [Fintype.sum_unique] at h1
    have hfn : (rankinFourTerm ∅ Q s ∘ eUnit) = fun _ : Unit ↦ (1 : ℝ) := by
      ext; simp [rankinFourTerm, eUnit]
    have hrhs : rankinFourProd ∅ Q s = 1 := by simp [rankinFourProd]
    rw [hfn, hrhs]; exact h1
  | @insert p T hpT ih =>
    have hpp : p.Prime := hT p (mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq ↦ hT q (mem_insert_of_mem hq)
    by_cases hQp : Q p
    · exact hasSum_rankin_four_tuple_step_pos hpp hpT hT' Q hQp hs (ih hT')
    · exact hasSum_rankin_four_tuple_step_neg hpp hpT hT' Q hQp hs (ih hT')

/-- Summability of the four-tuple Rankin parity-constrained sum over smooth integers and
squarefree subsets of primes `p ∈ (y, P]` for any `s > 0`. -/
theorem summable_rankin_four_tuple_sum (P : ℕ) (y x : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable
      (fun w : (Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P)) ×
          (((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset ×
            ((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset) ↦
        if x < (w.1.1 : ℝ) ∧ x < (w.1.2 : ℝ) ∧
            ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
              Even ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
                ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q))).factorization p)
        then
          ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
            ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q)) : ℕ) : ℝ) ^
            (-s)
        else 0) := by
  have hs0 := summable_factoredNumbers_rpow_neg (Nat.primesLE P) hs
  have hprod_n := hs0.mul_of_nonneg hs0 (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfin : Summable
      (fun d : ((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset ×
          ((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset ↦
        (((∏ q ∈ (d.1 : Finset ℕ), q) * (∏ q ∈ (d.2 : Finset ℕ), q) : ℕ) : ℝ) ^ (-s)) :=
    (hasSum_fintype _).summable
  have hprod_all := hprod_n.mul_of_nonneg hfin
    (fun _ ↦ by positivity) (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine hprod_all.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun w ↦ ?_
  split_ifs
  · rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · positivity

/-- Four-tuple Rankin divisor-Euler-product bound over `(Nat.primesLE P)`-factored pairs exceeding
`x ≥ 1` and squarefree prime subsets above `y`, with Rankin shift `δ ≥ 0` and `0 < s - δ`. -/
theorem rankin_four_tuple_sum_le_prod_primesLE (P : ℕ) (y : ℝ) {x s δ : ℝ} (hx : 1 ≤ x)
    (hδ : 0 ≤ δ) (hsδ : 0 < s - δ) :
    (∑' w : (Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P)) ×
        (((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset ×
          ((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset),
      if x < (w.1.1 : ℝ) ∧ x < (w.1.2 : ℝ) ∧
          ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
            Even ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
              ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q))).factorization p)
      then
        ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
          ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q)) : ℕ) : ℝ) ^
          (-s)
      else 0) ≤
      x ^ (-(2 * δ)) *
        (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y),
          (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2) *
        (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
          (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 8) := by
  have hhas := (hasSum_rankin_four_tuple_unrestricted (Nat.primesLE P)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) (fun p : ℕ ↦ y < (p : ℝ)) hsδ).mul_left
    (x ^ (-(2 * δ)))
  have hx0 : 0 < x := by linarith
  have hpt : ∀ w,
      (if x < (w.1.1 : ℝ) ∧ x < (w.1.2 : ℝ) ∧
          ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
            Even ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
              ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q))).factorization p)
      then
        ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
          ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q)) : ℕ) : ℝ) ^
          (-s)
      else 0) ≤
      x ^ (-(2 * δ)) *
        rankinFourTerm (Nat.primesLE P) (fun p : ℕ ↦ y < (p : ℝ)) (s - δ) w := by
    intro w
    by_cases hcond : x < (w.1.1 : ℝ) ∧ x < (w.1.2 : ℝ) ∧
        ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
          Even ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
            ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q))).factorization p)
    · obtain ⟨hn1, hn2, hev⟩ := hcond
      rw [ite_eq_left ⟨hn1, hn2, hev⟩]; unfold rankinFourTerm; rw [ite_eq_left hev]
      refine rankin_rpow_split_le hx hδ ?_
      have hD : ∀ d : ((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset,
          (1 : ℝ) ≤ ((∏ q ∈ (d : Finset ℕ), q : ℕ) : ℝ) := fun d ↦ by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun q hq ↦
          (Nat.prime_of_mem_primesLE (mem_of_mem_filter q (mem_powerset.mp d.2 hq))).ne_zero)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, sq]
      have h12 : x * x ≤ (w.1.1 : ℝ) * (w.1.2 : ℝ) := (mul_lt_mul'' hn1 hn2 hx0.le hx0.le).le
      exact h12.trans (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (hD w.2.1) (hD w.2.2)))
    · rw [ite_eq_right hcond]
      exact mul_nonneg (Real.rpow_nonneg hx0.le _) (rankinFourTerm_nonneg _ _ _ w)
  have htsum_le := (summable_rankin_four_tuple_sum P y x (by linarith : 0 < s)).tsum_le_tsum hpt
    hhas.summable
  rw [hhas.tsum_eq] at htsum_le
  unfold rankinFourProd at htsum_le
  have hnot_lt : (Nat.primesLE P).filter (fun p : ℕ ↦ ¬ y < (p : ℝ)) =
      (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y) := by ext p; simp [not_lt]
  rw [hnot_lt, ← mul_assoc] at htsum_le
  refine htsum_le.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_nonneg hx0.le _)
    (prod_nonneg fun _ _ ↦ sq_nonneg _)))
  refine prod_le_prod₀ (fun _ _ ↦ div_nonneg (by positivity) (sq_nonneg _)) fun p hp ↦ ?_
  exact one_add_six_add_sq_div_sq_le_inv_pow_eight (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (rpow_neg_lt_one_of_prime (Nat.prime_of_mem_primesLE (mem_of_mem_filter p hp)) (by linarith))

/-- Uniform four-tuple Rankin second-moment bound weighted by the smooth prime Euler factor
`∏_{p ≤ y} (1 - p ^ (-s)) ^ 2`. -/
theorem prod_primesLE_sq_mul_rankin_four_tuple_sum_le (P : ℕ) {y x s δ : ℝ} (hy : 1 ≤ y)
    (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hsδ : 1 / 2 < s - δ) :
    (∏ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y),
        (1 - (p : ℝ) ^ (-s)) ^ 2) *
      (∑' w : (Nat.factoredNumbers (Nat.primesLE P) × Nat.factoredNumbers (Nat.primesLE P)) ×
          (((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset ×
            ((Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))).powerset),
        if x < (w.1.1 : ℝ) ∧ x < (w.1.2 : ℝ) ∧
            ∀ p ∈ (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ)),
              Even ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
                ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q))).factorization p)
        then
          ((((w.1.1 : ℕ) * (w.1.2 : ℕ)) *
            ((∏ q ∈ (w.2.1 : Finset ℕ), q) * (∏ q ∈ (w.2.2 : Finset ℕ), q)) : ℕ) : ℝ) ^
            (-s)
        else 0) ≤
      Real.exp (32 * δ * Real.sqrt y) * x ^ (-(2 * δ)) * (1 + (2 * (s - δ) - 1)⁻¹) ^ 8 := by
  let S₁ : Finset ℕ := (Nat.primesLE P).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)
  let S₂ : Finset ℕ := (Nat.primesLE P).filter (fun p : ℕ ↦ y < (p : ℝ))
  have hS1 : (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) *
      (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2) ≤ Real.exp (32 * δ * Real.sqrt y) := by
    have h := prod_primesLE_filter_sq_mul_inv_sq_le P (s₁ := s - δ) (s₂ := s) hy (by linarith)
      (by linarith)
    rwa [sub_sub_cancel] at h
  have ht' : 0 < 2 * (s - δ) - 1 := by linarith
  have hS2_le : (∏ p ∈ S₂, (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 8) ≤
      (1 + (2 * (s - δ) - 1)⁻¹) ^ 8 := by
    have hrew : (2 * (s - δ)) = 1 + (2 * (s - δ) - 1) := by ring
    simpa only [← hrew] using
      prod_primesLE_filter_one_sub_inv_rpow_inv_pow_le P (fun p : ℕ ↦ y < (p : ℝ)) ht' 8
  have hxt_nn : 0 ≤ x ^ (-(2 * δ)) := Real.rpow_nonneg (by linarith) _
  calc (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) * _
      ≤ (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) *
          (x ^ (-(2 * δ)) * (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2) *
            (∏ p ∈ S₂, (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 8)) :=
        mul_le_mul_of_nonneg_left
          (rankin_four_tuple_sum_le_prod_primesLE P y hx hδ (by linarith))
          (prod_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ((∏ p ∈ S₁, (1 - (p : ℝ) ^ (-s)) ^ 2) *
          (∏ p ∈ S₁, (1 - (p : ℝ) ^ (-(s - δ)))⁻¹ ^ 2)) *
          x ^ (-(2 * δ)) * (∏ p ∈ S₂, (1 - (p : ℝ) ^ (-(2 * (s - δ))))⁻¹ ^ 8) := by ring
    _ ≤ Real.exp (32 * δ * Real.sqrt y) * x ^ (-(2 * δ)) * (1 + (2 * (s - δ) - 1)⁻¹) ^ 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hS1 hxt_nn) hS2_le
          (prod_one_sub_rpow_inv_pow_nonneg P y (by linarith) 8)
          (mul_nonneg (Real.exp_pos _).le hxt_nn)

end RankinSecondMoment

end PaperLib.NumberTheory.Analytic
