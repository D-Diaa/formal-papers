/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sub-Polynomial Bounds for Negative-Power Divisor Sums

Elementary Euler-product decomposition for the real-exponent divisor power sum
$\sigma_s(m) = \sum_{d \mid m} d^s$, truncated Euler-product constants $E(\sigma, P_0)$,
effective prime-threshold sub-polynomial upper bounds $\sum_{d \mid m} d^{-\sigma} \le
C(\sigma, \varepsilon)\,m^{\varepsilon}$ for all $\sigma, \varepsilon > 0$ and $m \in \mathbb{N}$,
and an explicit numerical bound at $(\sigma, \varepsilon) = (3/4, 1/16)$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerEulerConst`: truncated Euler-product
  constant $E(\sigma, P_0) = \prod_{p < P_0,\, p \text{ prime}} (1 - p^{-\sigma})^{-1}$.
* `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerThreshold`: effective prime cutoff
  $P_0(\sigma, \varepsilon) = \max(\lceil 2^{1/\sigma} \rceil, \lceil 2^{1/\varepsilon} \rceil)$.
* `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerConst`: effective sub-polynomial constant
  $C(\sigma, \varepsilon) = E(\sigma, P_0(\sigma, \varepsilon))$.

## Main results

* `PaperLib.NumberTheory.ArithmeticFunction.sum_divisors_rpow_eq_prod_primeFactors`: Euler-product
  identity $\sum_{d \mid m} d^s = \prod_{p \in m.\mathrm{primeFactors}} \sum_{e=0}^{v_p(m)}
  (p^s)^e$ for $m \ge 1$ and $s \in \mathbb{R}$.
* `PaperLib.NumberTheory.ArithmeticFunction.one_le_divisorPowerEulerConst`,
  `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerEulerConst_pos`,
  `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerEulerConst_mono_right`,
  `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerEulerConst_le_two_rpow_card`: positivity,
  monotonicity, and cardinality upper bound for $E(\sigma, P_0)$.
* `PaperLib.NumberTheory.ArithmeticFunction.sum_divisors_rpow_neg_le_of_threshold`: threshold
  bound $\sum_{d \mid m} d^{-\sigma} \le E(\sigma, P_0)\,m^{\varepsilon}$ under
  $(1 - P_0^{-\sigma})^{-1} \le P_0^{\varepsilon}$.
* `PaperLib.NumberTheory.ArithmeticFunction.sum_divisors_rpow_neg_le`,
  `PaperLib.NumberTheory.ArithmeticFunction.sum_divisors_inv_rpow_le`: effective sub-polynomial
  bounds for all $\sigma, \varepsilon > 0$ and $m \in \mathbb{N}$.
* `PaperLib.NumberTheory.ArithmeticFunction.sum_divisors_rpow_neg_three_fourths_le`: explicit
  bound $\sum_{d \mid m} (d^{3/4})^{-1} \le 1000\,m^{1/16}$ for all $m \in \mathbb{N}$.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008, DOI `10.1093/oso/9780199219858.001.0001`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics 163, American Mathematical Society, 2015,
  DOI `10.1090/gsm/163`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  DOI `10.1007/978-3-662-28579-4`.

## Tags

divisor sum, Euler product, negative power, sub-polynomial bound, arithmetic function
-/

public section

namespace PaperLib.NumberTheory.ArithmeticFunction

/-! ### Euler Product for Real-Exponent Divisor Power Sums -/

private lemma finset_prod_rpow {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ S, f i) ^ r = ∏ i ∈ S, (f i) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a S))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_divisors_prime_pow_rpow {p : ℕ} (hp : p.Prime) (k : ℕ) (s : ℝ) :
    (∑ a ∈ (p ^ k).divisors, (a : ℝ) ^ s) = ∑ e ∈ Finset.range (k + 1), ((p : ℝ) ^ s) ^ e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) (s : ℝ) :
    (∑ d ∈ (a * b).divisors, (d : ℝ) ^ s) =
      (∑ x ∈ a.divisors, (x : ℝ) ^ s) * (∑ y ∈ b.divisors, (y : ℝ) ^ s) := by
  have hprod :
      (∑ x ∈ a.divisors, (x : ℝ) ^ s) * (∑ y ∈ b.divisors, (y : ℝ) ^ s) =
        ∑ p ∈ a.divisors ×ˢ b.divisors, (p.fst : ℝ) ^ s * (p.snd : ℝ) ^ s := by
    rw [Finset.sum_mul_sum]
    exact (Finset.sum_product a.divisors b.divisors
      (fun p ↦ (p.fst : ℝ) ^ s * (p.snd : ℝ) ^ s)).symm
  rw [hprod]
  symm
  refine Finset.sum_bij (fun p _ ↦ p.fst * p.snd) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hxy.left.left hxy.right.left, mul_ne_zero hxy.left.right hxy.right.right⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    rw [Finset.mem_product] at h₁ h₂
    have hx₁ : x₁ ∣ a := Nat.dvd_of_mem_divisors h₁.left
    have hy₁ : y₁ ∣ b := Nat.dvd_of_mem_divisors h₁.right
    have hx₂ : x₂ ∣ a := Nat.dvd_of_mem_divisors h₂.left
    have hy₂ : y₂ ∣ b := Nat.dvd_of_mem_divisors h₂.right
    have hx₁₂ : x₁ = x₂ := by
      apply Nat.dvd_antisymm
      · exact ((hab.coprime_dvd_left hx₁).coprime_dvd_right hy₂).dvd_of_dvd_mul_right
          (heq ▸ dvd_mul_right x₁ y₁)
      · exact ((hab.coprime_dvd_left hx₂).coprime_dvd_right hy₁).dvd_of_dvd_mul_right
          (heq.symm ▸ dvd_mul_right x₂ y₂)
    have hy₁₂ : y₁ = y₂ := by
      have hx₁_pos : 0 < x₁ := Nat.pos_of_mem_divisors h₁.left
      rw [hx₁₂] at heq
      exact Nat.mul_left_cancel (hx₁₂ ▸ hx₁_pos) heq
    exact Prod.ext hx₁₂ hy₁₂
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨⟨d.gcd a, d.gcd b⟩, ?_, (hab.gcd_mul d).symm.trans (Nat.gcd_eq_left hd.1)⟩
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d a, left_ne_zero_of_mul hd.2⟩,
      ⟨Nat.gcd_dvd_right d b, right_ne_zero_of_mul hd.2⟩⟩
  · intro ⟨x, y⟩ _
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg y)]

/-- Euler-product identity for the real-exponent divisor power sum $\sigma_s(m) = \sum_{d \mid m}
d^s$ valid for every $m \ge 1$ and $s \in \mathbb{R}$, proved by strong induction on $m$ splitting
off the smallest prime factor $p = m.\mathrm{minFac}$ and $p^{v_p(m)} \parallel m$. -/
theorem sum_divisors_rpow_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    (∑ d ∈ m.divisors, (d : ℝ) ^ s) =
      ∏ p ∈ m.primeFactors, ∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ s) ^ e := by
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · simp
    · set p := m.minFac
      set k := m.factorization p
      set n := m / p ^ k
      have hm0 : m ≠ 0 := by omega
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hm0 hp_dvd
      have hmn : p ^ k * n = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hn_not_dvd : ¬ p ∣ n := Nat.not_dvd_ordCompl hp hm0
      have hn_pos : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with hn0 | hpos
        · rw [hn0, mul_zero] at hmn
          exact absurd hmn.symm hm0
        · exact hpos
      have hpk_gt_one : 1 < p ^ k := Nat.one_lt_pow hk_pos.ne' hp.one_lt
      have hn_lt : n < m := by
        calc n = 1 * n := (one_mul n).symm
          _ < p ^ k * n := Nat.mul_lt_mul_of_pos_right hpk_gt_one hn_pos
          _ = m := hmn
      have hcop : Nat.Coprime (p ^ k) n := (hp.coprime_iff_not_dvd.mpr hn_not_dvd).pow_left k
      have hsum :
          (∑ d ∈ m.divisors, (d : ℝ) ^ s) =
            (∑ e ∈ Finset.range (k + 1), ((p : ℝ) ^ s) ^ e) *
              ∏ q ∈ n.primeFactors,
                ∑ e ∈ Finset.range (n.factorization q + 1), ((q : ℝ) ^ s) ^ e := by
        rw [← hmn, sum_divisors_mul_of_coprime hcop s, sum_divisors_prime_pow_rpow hp k s,
          ih n hn_lt hn_pos s]
      have hpf : m.primeFactors = insert p n.primeFactors := by
        rw [← hmn, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega),
          Nat.primeFactors_prime_pow hk_pos.ne' hp, Finset.singleton_union]
      have hp_not_mem : p ∉ n.primeFactors :=
        fun hmem ↦ hn_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
      have hfac_p : m.factorization p = k := by
        rw [← hmn, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega),
          Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hn_not_dvd, add_zero]
      have hfac_q : ∀ q ∈ n.primeFactors, m.factorization q = n.factorization q := by
        intro q hq
        have hqp : q ≠ p := fun heq ↦ hp_not_mem (heq ▸ hq)
        rw [← hmn, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega),
          Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
          Finsupp.single_eq_of_ne hqp, zero_add]
      rw [hsum, hpf, Finset.prod_insert hp_not_mem, hfac_p]
      congr 1
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [hfac_q q hq]

/-! ### Truncated Euler-Product Constants -/

/-- Truncated Euler-product constant $E(\sigma, P_0) = \prod_{p < P_0,\, p \text{ prime}}
(1 - p^{-\sigma})^{-1}$ bounding the contribution of primes below $P_0$ to $\sigma_{-\sigma}(m)$. -/
noncomputable def divisorPowerEulerConst (σ : ℝ) (P₀ : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range P₀).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹

/-- Definitional unfolding of `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerEulerConst`. -/
theorem divisorPowerEulerConst_def (σ : ℝ) (P₀ : ℕ) :
    divisorPowerEulerConst σ P₀ =
      ∏ p ∈ (Finset.range P₀).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  rfl

/-- At cutoff `P₀ = 0`, the truncated Euler product is empty and equals `1`. -/
@[simp]
theorem divisorPowerEulerConst_zero (σ : ℝ) : divisorPowerEulerConst σ 0 = 1 := by
  simp [divisorPowerEulerConst]

/-- At cutoff `P₀ = 1`, no prime is strictly less than `1`, so the Euler product equals `1`. -/
@[simp]
theorem divisorPowerEulerConst_one (σ : ℝ) : divisorPowerEulerConst σ 1 = 1 := by
  have h : (Finset.range 1).filter Nat.Prime = ∅ := by decide
  rw [divisorPowerEulerConst_def, h, Finset.prod_empty]

/-- At cutoff `P₀ = 2`, no prime is strictly less than `2`, so the Euler product equals `1`. -/
@[simp]
theorem divisorPowerEulerConst_two (σ : ℝ) : divisorPowerEulerConst σ 2 = 1 := by
  have h : (Finset.range 2).filter Nat.Prime = ∅ := by decide
  rw [divisorPowerEulerConst_def, h, Finset.prod_empty]

private lemma one_lt_rpow_of_prime {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    1 < (p : ℝ) ^ σ :=
  Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hσ

private lemma rpow_neg_lt_one_of_prime {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-σ) < 1 := by
  rw [Real.rpow_neg (Nat.cast_nonneg p)]
  exact inv_lt_one_of_one_lt₀ (one_lt_rpow_of_prime hσ hp)

private lemma one_le_eulerFactor {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    1 ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hlt : (p : ℝ) ^ (-σ) < 1 := rpow_neg_lt_one_of_prime hσ hp
  have hpos : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  exact (one_le_inv₀ (by linarith)).mpr (by linarith)

private lemma eulerFactor_le_two {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
  have h2lt : 1 < (2 : ℝ) ^ σ := Real.one_lt_rpow one_lt_two hσ
  have h2neg : (2 : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ h2lt
  have hple : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (neg_nonpos.mpr hσ.le)
  exact inv_anti₀ (by linarith) (by linarith)

/-- For every `0 < σ` and `P₀ : ℕ`, `1 ≤ divisorPowerEulerConst σ P₀`. -/
theorem one_le_divisorPowerEulerConst {σ : ℝ} (hσ : 0 < σ) (P₀ : ℕ) :
    1 ≤ divisorPowerEulerConst σ P₀ := by
  rw [divisorPowerEulerConst_def]
  exact Finset.one_le_prod₀ fun p hp ↦ one_le_eulerFactor hσ (Finset.mem_filter.mp hp).2

/-- For every `0 < σ` and `P₀ : ℕ`, `0 < divisorPowerEulerConst σ P₀`. -/
theorem divisorPowerEulerConst_pos {σ : ℝ} (hσ : 0 < σ) (P₀ : ℕ) :
    0 < divisorPowerEulerConst σ P₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_divisorPowerEulerConst hσ P₀)

/-- Monotonicity of `divisorPowerEulerConst σ P₀` in the prime cutoff `P₀` for `0 < σ`. -/
@[gcongr]
theorem divisorPowerEulerConst_mono_right {σ : ℝ} (hσ : 0 < σ) {P₀ P₁ : ℕ} (hP : P₀ ≤ P₁) :
    divisorPowerEulerConst σ P₀ ≤ divisorPowerEulerConst σ P₁ := by
  rw [divisorPowerEulerConst_def, divisorPowerEulerConst_def]
  refine Finset.prod_le_prod_of_subset_of_one_le₀
    (Finset.filter_subset_filter _ (Finset.range_mono hP)) ?_ ?_
  · intro p hp
    exact le_trans zero_le_one (one_le_eulerFactor hσ (Finset.mem_filter.mp hp).2)
  · intro p hp _
    exact one_le_eulerFactor hσ (Finset.mem_filter.mp hp).2

/-- Uniform prime-count upper bound for the truncated Euler-product constant:
`divisorPowerEulerConst σ P₀ ≤ ((1 - 2 ^ (-σ))⁻¹) ^ #((range P₀).filter Nat.Prime)`. -/
theorem divisorPowerEulerConst_le_two_rpow_card {σ : ℝ} (hσ : 0 < σ) (P₀ : ℕ) :
    divisorPowerEulerConst σ P₀ ≤
      ((1 - (2 : ℝ) ^ (-σ))⁻¹) ^ ((Finset.range P₀).filter Nat.Prime).card := by
  rw [divisorPowerEulerConst_def]
  calc ∏ p ∈ (Finset.range P₀).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ ∏ _p ∈ (Finset.range P₀).filter Nat.Prime, (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro p hp
          exact le_trans zero_le_one (one_le_eulerFactor hσ (Finset.mem_filter.mp hp).2)
        · intro p hp
          exact eulerFactor_le_two hσ (Finset.mem_filter.mp hp).2
    _ = ((1 - (2 : ℝ) ^ (-σ))⁻¹) ^ ((Finset.range P₀).filter Nat.Prime).card :=
        Finset.prod_const _

/-! ### Threshold and Effective Sub-Polynomial Divisor Bounds -/

/-- Prime-threshold sub-polynomial upper bound on $\sum_{d \mid m} d^{-\sigma}$: for `0 < σ`,
`0 ≤ ε`, and any cutoff `2 ≤ P₀` satisfying `(1 - P₀ ^ (-σ))⁻¹ ≤ P₀ ^ ε`, every `m : ℕ`
satisfies `(∑ d ∈ m.divisors, (d : ℝ) ^ (-σ)) ≤ divisorPowerEulerConst σ P₀ * (m : ℝ) ^ ε`. -/
theorem sum_divisors_rpow_neg_le_of_threshold {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    {P₀ : ℕ} (hP₀ : 2 ≤ P₀) (htail : (1 - (P₀ : ℝ) ^ (-σ))⁻¹ ≤ (P₀ : ℝ) ^ ε) (m : ℕ) :
    (∑ d ∈ m.divisors, (d : ℝ) ^ (-σ)) ≤ divisorPowerEulerConst σ P₀ * (m : ℝ) ^ ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.divisors_zero, Finset.sum_empty, Nat.cast_zero]
    exact mul_nonneg (divisorPowerEulerConst_pos hσ P₀).le (Real.rpow_nonneg le_rfl _)
  · rw [sum_divisors_rpow_eq_prod_primeFactors hm (-σ)]
    have hgeom : ∀ p ∈ m.primeFactors,
        ∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ (-σ)) ^ e ≤
          (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hlt : (p : ℝ) ^ (-σ) < 1 := rpow_neg_lt_one_of_prime hσ hp_pr
      have hnonneg : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
      have h1sub_pos : 0 < 1 - (p : ℝ) ^ (-σ) := sub_pos.mpr hlt
      have hmul :
          (1 - (p : ℝ) ^ (-σ)) *
            ∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ (-σ)) ^ e ≤ 1 := by
        rw [mul_comm, geom_sum_mul_neg]
        linarith [pow_nonneg hnonneg (m.factorization p + 1)]
      rw [inv_eq_one_div, le_div_iff₀' h1sub_pos]
      exact hmul
    have hprod_euler :
        ∏ p ∈ m.primeFactors, ∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ (-σ)) ^ e ≤
          ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
      refine Finset.prod_le_prod₀ ?_ hgeom
      intro p _
      exact Finset.sum_nonneg fun e _ ↦ pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) e
    have hsplit :
        ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ =
          (∏ p ∈ m.primeFactors.filter (fun p ↦ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹) *
            (∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹) :=
      (Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p ↦ p < P₀) _).symm
    have hsmall :
        ∏ p ∈ m.primeFactors.filter (fun p ↦ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
          divisorPowerEulerConst σ P₀ := by
      rw [divisorPowerEulerConst_def]
      refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
      · intro p hp
        exact le_trans zero_le_one
          (one_le_eulerFactor hσ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
      · intro p hp _
        exact one_le_eulerFactor hσ (Finset.mem_filter.mp hp).2
    have hlarge :
        ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
          (m : ℝ) ^ ε := by
      have hP₀_gt_one : (1 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 1 < P₀)
      have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := lt_trans zero_lt_one hP₀_gt_one
      have hP₀_rpow_gt : 1 < (P₀ : ℝ) ^ σ := Real.one_lt_rpow hP₀_gt_one hσ
      have hP₀_neg_lt : (P₀ : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg hP₀_pos.le]
        exact inv_lt_one_of_one_lt₀ hP₀_rpow_gt
      have hstep1 :
          ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
            ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀),
              ((p ^ m.factorization p : ℕ) : ℝ) ^ ε := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro p hp
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          exact le_trans zero_le_one (one_le_eulerFactor hσ hp_pr)
        · intro p hp
          have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
          have hp_ge : P₀ ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
          have hp_neg_le : (p : ℝ) ^ (-σ) ≤ (P₀ : ℝ) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos hP₀_pos (by exact_mod_cast hp_ge) (neg_nonpos.mpr hσ.le)
          have h_inv_le : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ (1 - (P₀ : ℝ) ^ (-σ))⁻¹ :=
            inv_anti₀ (sub_pos.mpr hP₀_neg_lt) (by linarith)
          have hP₀_le_p_rpow : (P₀ : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
            Real.rpow_le_rpow hP₀_pos.le (by exact_mod_cast hp_ge) hε
          have hfac_pos : 1 ≤ m.factorization p :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_mem) hm.ne'
              (Nat.dvd_of_mem_primeFactors hp_mem)
          have hfac_ne : m.factorization p ≠ 0 := by omega
          have hp_le_pow : p ≤ p ^ m.factorization p := Nat.le_self_pow hfac_ne p
          have hp_rpow_le : (p : ℝ) ^ ε ≤ ((p ^ m.factorization p : ℕ) : ℝ) ^ ε :=
            Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast hp_le_pow) hε
          exact h_inv_le.trans (htail.trans (hP₀_le_p_rpow.trans hp_rpow_le))
      have hstep2 :
          ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), ((p ^ m.factorization p : ℕ) : ℝ) ^ ε ≤
            ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) ^ ε := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _) ?_ ?_
        · intro q _
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · intro q hq _
          have hq_pos : 1 ≤ q ^ m.factorization q :=
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
          exact Real.one_le_rpow (by exact_mod_cast hq_pos) hε
      have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
        have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
          rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self hm.ne'
        conv_lhs => rw [← hfac]
        rw [Nat.cast_prod]
      calc ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹
          ≤ ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) ^ ε := hstep1.trans hstep2
        _ = (∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ)) ^ ε :=
            (finset_prod_rpow _ _ (fun p _ ↦ Nat.cast_nonneg _) ε).symm
        _ = (m : ℝ) ^ ε := by rw [← hm_prod]
    have hsmall_nonneg :
        0 ≤ ∏ p ∈ m.primeFactors.filter (fun p ↦ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹ :=
      Finset.prod_nonneg fun p hp ↦
        le_trans zero_le_one (one_le_eulerFactor hσ
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
    have hlarge_nonneg :
        0 ≤ ∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹ :=
      Finset.prod_nonneg fun p hp ↦
        le_trans zero_le_one (one_le_eulerFactor hσ
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
    calc ∏ p ∈ m.primeFactors, ∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ (-σ)) ^ e
        ≤ ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := hprod_euler
      _ = (∏ p ∈ m.primeFactors.filter (fun p ↦ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹) *
            (∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (1 - (p : ℝ) ^ (-σ))⁻¹) := hsplit
      _ ≤ divisorPowerEulerConst σ P₀ * (m : ℝ) ^ ε :=
          mul_le_mul hsmall hlarge hlarge_nonneg (divisorPowerEulerConst_pos hσ P₀).le

/-- Effective prime cutoff `max ⌈2 ^ (1 / σ)⌉ ⌈2 ^ (1 / ε)⌉` guaranteeing both
`(1 - P₀ ^ (-σ))⁻¹ ≤ 2` and `2 ≤ P₀ ^ ε` when `0 < σ` and `0 < ε`. -/
noncomputable def divisorPowerThreshold (σ ε : ℝ) : ℕ :=
  max (Nat.ceil ((2 : ℝ) ^ (1 / σ))) (Nat.ceil ((2 : ℝ) ^ (1 / ε)))

/-- Definitional unfolding of `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerThreshold`. -/
theorem divisorPowerThreshold_def (σ ε : ℝ) :
    divisorPowerThreshold σ ε =
      max (Nat.ceil ((2 : ℝ) ^ (1 / σ))) (Nat.ceil ((2 : ℝ) ^ (1 / ε))) := by
  rfl

/-- Effective sub-polynomial constant `divisorPowerEulerConst σ (divisorPowerThreshold σ ε)` for
the bound $\sum_{d \mid m} d^{-\sigma} \le C(\sigma, \varepsilon)\,m^{\varepsilon}$. -/
noncomputable def divisorPowerConst (σ ε : ℝ) : ℝ :=
  divisorPowerEulerConst σ (divisorPowerThreshold σ ε)

/-- Definitional unfolding of `PaperLib.NumberTheory.ArithmeticFunction.divisorPowerConst`. -/
theorem divisorPowerConst_def (σ ε : ℝ) :
    divisorPowerConst σ ε = divisorPowerEulerConst σ (divisorPowerThreshold σ ε) := by
  rfl

/-- For every `0 < σ` and `ε : ℝ`, `1 ≤ divisorPowerConst σ ε`. -/
theorem one_le_divisorPowerConst {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    1 ≤ divisorPowerConst σ ε := by
  rw [divisorPowerConst_def]
  exact one_le_divisorPowerEulerConst hσ (divisorPowerThreshold σ ε)

/-- For every `0 < σ` and `ε : ℝ`, `0 < divisorPowerConst σ ε`. -/
theorem divisorPowerConst_pos {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    0 < divisorPowerConst σ ε :=
  lt_of_lt_of_le zero_lt_one (one_le_divisorPowerConst hσ ε)

/-- Effective sub-polynomial upper bound on negative-power divisor sums: for all `0 < σ`, `0 < ε`,
and `m : ℕ`, `(∑ d ∈ m.divisors, (d : ℝ) ^ (-σ)) ≤ divisorPowerConst σ ε * (m : ℝ) ^ ε`. -/
theorem sum_divisors_rpow_neg_le {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (m : ℕ) :
    (∑ d ∈ m.divisors, (d : ℝ) ^ (-σ)) ≤ divisorPowerConst σ ε * (m : ℝ) ^ ε := by
  set P₀ := divisorPowerThreshold σ ε
  have h1σ : 0 < 1 / σ := one_div_pos.mpr hσ
  have h2σ_gt : (1 : ℝ) < (2 : ℝ) ^ (1 / σ) := Real.one_lt_rpow one_lt_two h1σ
  have hceilσ_gt : 1 < Nat.ceil ((2 : ℝ) ^ (1 / σ)) := by
    exact_mod_cast lt_of_lt_of_le h2σ_gt (Nat.le_ceil _)
  have hP₀ : 2 ≤ P₀ := by
    change 2 ≤ divisorPowerThreshold σ ε
    rw [divisorPowerThreshold_def]
    exact le_trans (by omega : 2 ≤ Nat.ceil ((2 : ℝ) ^ (1 / σ))) (le_max_left _ _)
  have hP₀_ge_σ : (2 : ℝ) ^ (1 / σ) ≤ (P₀ : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    change ((Nat.ceil ((2 : ℝ) ^ (1 / σ)) : ℕ) : ℝ) ≤ (divisorPowerThreshold σ ε : ℝ)
    rw [divisorPowerThreshold_def]
    exact_mod_cast (le_max_left (Nat.ceil ((2 : ℝ) ^ (1 / σ))) (Nat.ceil ((2 : ℝ) ^ (1 / ε))))
  have hP₀_pow_σ : (2 : ℝ) ≤ (P₀ : ℝ) ^ σ := by
    calc (2 : ℝ) = (2 : ℝ) ^ ((1 / σ) * σ) := by
          rw [one_div_mul_cancel hσ.ne', Real.rpow_one]
      _ = ((2 : ℝ) ^ (1 / σ)) ^ σ := Real.rpow_mul (by norm_num) (1 / σ) σ
      _ ≤ (P₀ : ℝ) ^ σ := Real.rpow_le_rpow (by positivity) hP₀_ge_σ hσ.le
  have hP₀_neg_le : (P₀ : ℝ) ^ (-σ) ≤ 1 / 2 := by
    rw [Real.rpow_neg (Nat.cast_nonneg P₀)]
    calc ((P₀ : ℝ) ^ σ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hP₀_pow_σ
      _ = 1 / 2 := by norm_num
  have h_inv_le : (1 - (P₀ : ℝ) ^ (-σ))⁻¹ ≤ 2 := by
    calc (1 - (P₀ : ℝ) ^ (-σ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num
  have hP₀_ge_ε : (2 : ℝ) ^ (1 / ε) ≤ (P₀ : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    change ((Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℕ) : ℝ) ≤ (divisorPowerThreshold σ ε : ℝ)
    rw [divisorPowerThreshold_def]
    exact_mod_cast (le_max_right (Nat.ceil ((2 : ℝ) ^ (1 / σ))) (Nat.ceil ((2 : ℝ) ^ (1 / ε))))
  have hP₀_pow_ε : (2 : ℝ) ≤ (P₀ : ℝ) ^ ε := by
    calc (2 : ℝ) = (2 : ℝ) ^ ((1 / ε) * ε) := by
          rw [one_div_mul_cancel hε.ne', Real.rpow_one]
      _ = ((2 : ℝ) ^ (1 / ε)) ^ ε := Real.rpow_mul (by norm_num) (1 / ε) ε
      _ ≤ (P₀ : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hP₀_ge_ε hε.le
  rw [divisorPowerConst_def]
  exact sum_divisors_rpow_neg_le_of_threshold hσ hε.le hP₀ (h_inv_le.trans hP₀_pow_ε) m

/-- Reciprocal-form sub-polynomial upper bound on divisor sums: for all `0 < σ`, `0 < ε`, and
`m : ℕ`, `(∑ d ∈ m.divisors, ((d : ℝ) ^ σ)⁻¹) ≤ divisorPowerConst σ ε * (m : ℝ) ^ ε`. -/
theorem sum_divisors_inv_rpow_le {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (m : ℕ) :
    (∑ d ∈ m.divisors, ((d : ℝ) ^ σ)⁻¹) ≤ divisorPowerConst σ ε * (m : ℝ) ^ ε := by
  have h := sum_divisors_rpow_neg_le hσ hε m
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact (Real.rpow_neg (Nat.cast_nonneg d) σ).symm

/-! ### Explicit Bound at Exponent Three-Fourths -/

/-- Explicit numerical bound at exponent `3 / 4`: for every `m : ℕ`,
`(∑ d ∈ m.divisors, ((d : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ≤ 1000 * (m : ℝ) ^ ((1 : ℝ) / 16)`. -/
theorem sum_divisors_rpow_neg_three_fourths_le (m : ℕ) :
    (∑ d ∈ m.divisors, ((d : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ≤ 1000 * (m : ℝ) ^ ((1 : ℝ) / 16) := by
  have h16_neg : (16 : ℝ) ^ (-((3 : ℝ) / 4)) = 1 / 8 := by
    calc (16 : ℝ) ^ (-((3 : ℝ) / 4))
        = ((2 : ℝ) ^ (4 : ℝ)) ^ (-((3 : ℝ) / 4)) := by norm_num
      _ = (2 : ℝ) ^ ((4 : ℝ) * (-((3 : ℝ) / 4))) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
      _ = 1 / 8 := by norm_num
  have htail16 : (1 - (16 : ℝ) ^ (-((3 : ℝ) / 4)))⁻¹ ≤ (16 : ℝ) ^ ((1 : ℝ) / 16) := by
    have h_inv : (1 - (16 : ℝ) ^ (-((3 : ℝ) / 4)))⁻¹ = 8 / 7 := by
      rw [h16_neg]
      norm_num
    have h4 : (8 / 7 : ℝ) ^ 4 ≤ 2 := by norm_num
    have h16_pow : (8 / 7 : ℝ) ^ (16 : ℕ) ≤ 16 := by
      calc (8 / 7 : ℝ) ^ (16 : ℕ) = ((8 / 7 : ℝ) ^ 4) ^ 4 := by ring
        _ ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) h4 4
        _ = 16 := by norm_num
    rw [h_inv]
    calc (8 / 7 : ℝ) = ((8 / 7 : ℝ) ^ ((16 : ℕ) : ℝ)) ^ ((1 : ℝ) / 16) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (16 : ℝ) ^ ((1 : ℝ) / 16) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          rw [Real.rpow_natCast]
          exact h16_pow
  have hsum :
      (∑ d ∈ m.divisors, ((d : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ≤
        divisorPowerEulerConst ((3 : ℝ) / 4) 16 * (m : ℝ) ^ ((1 : ℝ) / 16) := by
    have h := sum_divisors_rpow_neg_le_of_threshold (σ := (3 : ℝ) / 4) (ε := (1 : ℝ) / 16)
      (by norm_num) (by norm_num) (P₀ := 16) (by decide) htail16 m
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact (Real.rpow_neg (Nat.cast_nonneg d) ((3 : ℝ) / 4)).symm
  have h2_neg_pow : ((2 : ℝ) ^ (-((3 : ℝ) / 4))) ^ 4 = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2_neg_le : (2 : ℝ) ^ (-((3 : ℝ) / 4)) ≤ 2 / 3 := by
    have hle4 : ((2 : ℝ) ^ (-((3 : ℝ) / 4))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
      rw [h2_neg_pow]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hle4
  have h1sub_ge : (1 / 3 : ℝ) ≤ 1 - (2 : ℝ) ^ (-((3 : ℝ) / 4)) := by linarith
  have h2inv_le : (1 - (2 : ℝ) ^ (-((3 : ℝ) / 4)))⁻¹ ≤ 3 := by
    calc (1 - (2 : ℝ) ^ (-((3 : ℝ) / 4)))⁻¹ ≤ (1 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1sub_ge
      _ = 3 := by norm_num
  have hcard : ((Finset.range 16).filter Nat.Prime).card = 6 := by decide
  have heuler_le : divisorPowerEulerConst ((3 : ℝ) / 4) 16 ≤ 1000 := by
    calc divisorPowerEulerConst ((3 : ℝ) / 4) 16
        ≤ ((1 - (2 : ℝ) ^ (-((3 : ℝ) / 4)))⁻¹) ^ ((Finset.range 16).filter Nat.Prime).card :=
          divisorPowerEulerConst_le_two_rpow_card (by norm_num) 16
      _ = ((1 - (2 : ℝ) ^ (-((3 : ℝ) / 4)))⁻¹) ^ 6 := by rw [hcard]
      _ ≤ (3 : ℝ) ^ 6 := by
          refine pow_le_pow_left₀ ?_ h2inv_le 6
          exact inv_nonneg.mpr (by linarith)
      _ ≤ 1000 := by norm_num
  exact hsum.trans (mul_le_mul_of_nonneg_right heuler_le (Real.rpow_nonneg (Nat.cast_nonneg m) _))

/-! ### Sanity Checks -/

example : (∑ d ∈ (6 : ℕ).divisors, (d : ℝ) ^ (-((1 : ℝ) / 2))) ≤
    divisorPowerConst (1 / 2) (1 / 4) * (6 : ℝ) ^ ((1 : ℝ) / 4) :=
  sum_divisors_rpow_neg_le (by norm_num) (by norm_num) 6

example : (∑ d ∈ (12 : ℕ).divisors, ((d : ℝ) ^ ((3 : ℝ) / 4))⁻¹) ≤
    1000 * (12 : ℝ) ^ ((1 : ℝ) / 16) :=
  sum_divisors_rpow_neg_three_fourths_le 12

end PaperLib.NumberTheory.ArithmeticFunction

end
