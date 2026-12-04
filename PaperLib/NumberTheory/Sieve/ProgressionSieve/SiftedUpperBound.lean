/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs

import Mathlib.Tactic

/-!
# Selberg's Uniform Weight Bound and the $\Lambda^2$ Sieve Upper Bound

This module develops Selberg's uniform bound $|\lambda_d^{\mathrm{opt}}| \le 1$ on the optimal
quadratic-sieve weights and derives the general Selberg $\Lambda^2$ sieve upper bound with explicit
level-distribution remainder control (Friedlander–Iwaniec, *Opera de Cribro*, Chapter 7, Lemma 7.2
and Theorem 7.1), together with its classical linear-sieve interval specialization and sharpness
counterexamples:

1. **Selberg's uniform weight bound (`abs_selbergOptWeight_le_one`, Lemma 7.2)**:
   For every sifting modulus `P : ℕ`, Selberg density `D : SelbergDensity P`, truncation level
   `z : ℝ`, and index `d : ℕ`, the optimal weight satisfies `|selbergOptWeight P D z d| ≤ 1` (and
   hence lies in `[-1, 1]` with square at most `1`). The proof factors multiples `r = d * m` in
   `selbergSupport P z` via `m ∈ selbergSupport P (z / d)` coprime to `d`, expands
   `(normDensity D d * recipExcess D d)⁻¹ = ∑ k ∈ d.divisors, (recipExcess D k)⁻¹`, and injects
   pairs `(k, m)` into `selbergSupport P z` via `(k, m) ↦ k * m` using `gcd(k * m, d) = k`.
2. **General Selberg $\Lambda^2$ sieve upper bound (`siftedWeightSum_le_quadForm_add_remainder`
   and `selberg_lambda_sq_sieve_bound`, Theorem 7.1)**:
   Pointwise square nonnegativity and the coprime evaluation `1 ^ 2 = 1` bound `siftedWeightSum`
   above by the weighted squared divisor sum for any nonnegative sequence `a` and normalized
   weights `lam 1 = 1`. Expanding the square and substituting `A_d = X g(d) + r_d` yields the
   quadratic-form plus remainder decomposition, which specializes at `lam = selbergOptWeight P D z`
   via `|selbergOptWeight P D z d| ≤ 1` to `D.g 1 * X / selbergSumG P D z` plus the double sum of
   `|sieveRemainder S a X D.g (Nat.lcm d₁ d₂)|`.
3. **Bounded-multiplicative remainder specialization (`|r_d| ≤ 1` on integer intervals)**:
   For `S = Finset.Ioc M (M + N)` with unit weights `a ≡ 1`, scale `X = N`, and
   `reciprocalSieveDensity P`, every `d ≥ 1` has `|r_d| ≤ 1`, giving the explicit
   `+ ((selbergSupport P z).card : ℝ) ^ 2` and `+ z ^ 2` classical Selberg upper bounds.
4. **Sharpness and parity-phenomenon witnesses**:
   Explicit counterexamples show that weight nonnegativity `∀ n ∈ S, 0 ≤ a n` cannot be dropped,
   and a concrete `[1, 2k]` (`P = 2`) sifting analysis shows exact equality of the $\Lambda^2$
   bound alongside unavoidable inclusion and congruence-sum indistinguishability of odd squarefree
   composites when `z < X`.

## Main declarations

* `ProgressionSieve.filter_dvd_selbergSupport_sum_eq`,
  `ProgressionSieve.normDensity_inv_mul_filter_dvd_sum_le`,
  `ProgressionSieve.abs_selbergOptWeight_le_one`,
  `ProgressionSieve.selbergOptWeight_mem_Icc`,
  `ProgressionSieve.sq_selbergOptWeight_le_one`.
* `ProgressionSieve.sq_sum_selbergSupport_dvd_of_coprime`,
  `ProgressionSieve.siftedWeightSum_le_weighted_sq_sum`,
  `ProgressionSieve.weighted_sq_sum_eq_quadForm_add_remainder`,
  `ProgressionSieve.siftedWeightSum_le_quadForm_add_remainder`,
  `ProgressionSieve.selberg_lambda_sq_sieve_bound`,
  `ProgressionSieve.selberg_lambda_sq_sieve_bound_of_remainder_le`.
* `ProgressionSieve.divisorMultiplesSum_Ioc_const_one`,
  `ProgressionSieve.abs_sieveRemainder_Ioc_reciprocal_le_one`,
  `ProgressionSieve.siftedWeightSum_Ioc_le_card_sq`,
  `ProgressionSieve.siftedWeightSum_Ioc_le_add_sq`.
* `ProgressionSieve.exists_neg_weight_siftedWeightSum_gt_sq_majorant`,
  `ProgressionSieve.parity_witness_even_sieve_exact_and_composites`,
  `ProgressionSieve.parity_witness_congruence_indistinguishable`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### Internal Multiplicative and Diagonalization Bridges -/

private lemma sub_normDensity_eq {P : ℕ} (D : SelbergDensity P) (d : ℕ) :
    normDensity D d = D.g d / D.g 1 := rfl

private lemma sub_recipExcess_eq {P : ℕ} (D : SelbergDensity P) (r : ℕ) :
    recipExcess D r = ∏ p ∈ r.primeFactors, (D.g 1 - D.g p) / D.g p := rfl

private lemma sub_selbergSumG_eq (P : ℕ) (D : SelbergDensity P) (z : ℝ) :
    selbergSumG P D z = ∑ r ∈ selbergSupport P z, (recipExcess D r)⁻¹ := rfl

private lemma sub_selbergQuadForm_eq (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z lam =
      ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
        lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1) := rfl

private lemma sub_selbergOptWeight_eq (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    selbergOptWeight P D z d =
      if d ∈ selbergSupport P z then
        (ArithmeticFunction.moebius d : ℝ) / (normDensity D d * selbergSumG P D z) *
          ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹
      else 0 := rfl

private lemma sub_siftedWeightSum_eq (S : Finset ℕ) (a : ℕ → ℝ) (P : ℕ) :
    siftedWeightSum S a P = ∑ n ∈ S.filter (fun n ↦ Nat.Coprime n P), a n := rfl

private lemma sub_divisorMultiplesSum_eq (S : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    divisorMultiplesSum S a d = ∑ n ∈ S.filter (fun n ↦ d ∣ n), a n := rfl

private lemma sub_sieveRemainder_eq (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ) (d : ℕ) :
    sieveRemainder S a X g d = divisorMultiplesSum S a d - X * g d := rfl

private lemma sub_coprime_div_of_squarefree {d k : ℕ} (hd : Squarefree d) (hk : k ∣ d) :
    Nat.Coprime k (d / k) := by
  have hmul : k * (d / k) = d := Nat.mul_div_cancel' hk
  rw [← hmul, Nat.squarefree_mul_iff] at hd
  exact hd.1

private lemma sub_le_z_of_mem_selbergSupport {P d : ℕ} {z : ℝ} (hd : d ∈ selbergSupport P z) :
    1 ≤ z ∧ (d : ℝ) ≤ z := by
  rw [mem_selbergSupport_iff] at hd
  obtain ⟨⟨hd1, hdz⟩, _, _⟩ := hd
  have hfloor_pos : 0 < ⌊z⌋₊ := lt_of_lt_of_le Nat.zero_lt_one (le_trans hd1 hdz)
  have hz_nonneg : 0 ≤ z := le_of_lt (Nat.pos_of_floor_pos hfloor_pos)
  have hdz_real : (d : ℝ) ≤ z := le_trans (by exact_mod_cast hdz) (Nat.floor_le hz_nonneg)
  exact ⟨le_trans (by exact_mod_cast hd1) hdz_real, hdz_real⟩

private lemma sub_normDensity_mul_coprime {P m n : ℕ} (D : SelbergDensity P)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) (hmP : m ∣ P) (hnP : n ∣ P)
    (hcop : Nat.Coprime m n) :
    normDensity D (m * n) = normDensity D m * normDensity D n := by
  rw [sub_normDensity_eq, sub_normDensity_eq, sub_normDensity_eq]
  have hg1 : D.g 1 ≠ 0 := D.g_one_pos.ne'
  calc
    D.g (m * n) / D.g 1 = (D.g (m * n) * D.g 1) / (D.g 1 * D.g 1) := by
      rw [mul_div_mul_right _ _ hg1]
    _ = (D.g m * D.g n) / (D.g 1 * D.g 1) := by
      rw [D.mul_coprime hm_sq hn_sq hmP hnP hcop]
    _ = (D.g m / D.g 1) * (D.g n / D.g 1) := (div_mul_div_comm _ _ _ _).symm

private lemma sub_normDensity_prod_primes {P : ℕ} (D : SelbergDensity P) (s : Finset ℕ)
    (hs_prime : ∀ p ∈ s, p.Prime) (hs_dvd : ∀ p ∈ s, p ∣ P) :
    Squarefree (∏ p ∈ s, p) ∧
      (∏ p ∈ s, p) ∣ P ∧
      normDensity D (∏ p ∈ s, p) = ∏ p ∈ s, normDensity D p := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simp, by simp, by simp [normDensity_one]⟩
  | @insert p t hp_not_mem ih =>
    have hp : p.Prime := hs_prime p (Finset.mem_insert_self p t)
    have hpP : p ∣ P := hs_dvd p (Finset.mem_insert_self p t)
    have ht_prime : ∀ q ∈ t, q.Prime := fun q hq ↦ hs_prime q (Finset.mem_insert_of_mem hq)
    have ht_dvd : ∀ q ∈ t, q ∣ P := fun q hq ↦ hs_dvd q (Finset.mem_insert_of_mem hq)
    obtain ⟨ht_sq, htP, ht_eq⟩ := ih ht_prime ht_dvd
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := by
      refine Nat.coprime_prod_right_iff.mpr (fun q hq ↦ ?_)
      exact (Nat.coprime_primes hp (ht_prime q hq)).mpr (fun hpq ↦ hp_not_mem (hpq ▸ hq))
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem]
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, ht_sq⟩,
      hcop.mul_dvd_of_dvd_of_dvd hpP htP, ?_⟩
    rw [sub_normDensity_mul_coprime D hp.squarefree ht_sq hpP htP hcop, ht_eq]

private lemma sub_normDensity_eq_prod_primeFactors {P d : ℕ} (D : SelbergDensity P)
    (hd_sq : Squarefree d) (hdP : d ∣ P) :
    normDensity D d = ∏ p ∈ d.primeFactors, normDensity D p := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
  have h_all := sub_normDensity_prod_primes D d.primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
    (fun p hp ↦ dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdP)
  rw [← hprod]
  exact h_all.2.2.trans (Finset.prod_congr (by rw [hprod]) (fun _ _ ↦ rfl))

private lemma sub_normDensity_pos {P d : ℕ} (D : SelbergDensity P)
    (hd_sq : Squarefree d) (hdP : d ∣ P) :
    0 < normDensity D d := by
  rw [sub_normDensity_eq_prod_primeFactors D hd_sq hdP]
  refine Finset.prod_pos (fun p hp ↦ ?_)
  rw [sub_normDensity_eq]
  exact div_pos (D.prime_pos (Nat.prime_of_mem_primeFactors hp)
    (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdP)) D.g_one_pos

private lemma sub_recipExcess_mul_coprime {P m n : ℕ} (D : SelbergDensity P)
    (hcop : Nat.Coprime m n) :
    recipExcess D (m * n) = recipExcess D m * recipExcess D n := by
  rw [sub_recipExcess_eq, sub_recipExcess_eq, sub_recipExcess_eq,
    Nat.Coprime.primeFactors_mul hcop]
  exact Finset.prod_union hcop.disjoint_primeFactors

private lemma sub_recipExcess_inv_mul_coprime {P m n : ℕ} (D : SelbergDensity P)
    (hcop : Nat.Coprime m n) :
    (recipExcess D (m * n))⁻¹ = (recipExcess D m)⁻¹ * (recipExcess D n)⁻¹ := by
  rw [sub_recipExcess_mul_coprime D hcop, mul_inv]

private lemma sub_recipExcess_pos {P r : ℕ} (D : SelbergDensity P) (hrP : r ∣ P) :
    0 < recipExcess D r := by
  rw [sub_recipExcess_eq]
  refine Finset.prod_pos (fun p hp ↦ ?_)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpP : p ∣ P := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hrP
  exact div_pos (sub_pos.mpr (D.prime_lt_one hp_prime hpP)) (D.prime_pos hp_prime hpP)

private lemma sub_selbergSumG_pos {P : ℕ} (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    0 < selbergSumG P D z := by
  rw [sub_selbergSumG_eq]
  have h1 : 1 ∈ selbergSupport P z := one_mem_selbergSupport P hz
  have hnonneg : ∀ r ∈ selbergSupport P z, 0 ≤ (recipExcess D r)⁻¹ := fun r hr ↦
    inv_nonneg.mpr (le_of_lt (sub_recipExcess_pos D (mem_selbergSupport_iff.mp hr).2.2))
  have h1_pos : 0 < (recipExcess D 1)⁻¹ := by
    rw [recipExcess_one, inv_one]
    exact one_pos
  exact lt_of_lt_of_le h1_pos (Finset.single_le_sum hnonneg h1)

private lemma sub_normDensity_inv_eq_sum_divisors {P d : ℕ} (D : SelbergDensity P)
    (hd_sq : Squarefree d) (hdP : d ∣ P) :
    (normDensity D d)⁻¹ = ∑ j ∈ d.divisors, recipExcess D j := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun r ↦ if r = 0 then 0 else recipExcess D r, ite_eq_left rfl⟩
  have hf_mult : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨?_, ?_⟩
    · change (if (1 : ℕ) = 0 then (0 : ℝ) else recipExcess D 1) = 1
      rw [ite_eq_right one_ne_zero, recipExcess_one]
    · intro m n hm hn hmn
      change (if m * n = 0 then 0 else recipExcess D (m * n)) =
        (if m = 0 then 0 else recipExcess D m) * (if n = 0 then 0 else recipExcess D n)
      rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn]
      exact sub_recipExcess_mul_coprime D hmn
  have hprod_sum : ∏ p ∈ d.primeFactors, (1 + f p) = ∑ j ∈ d.divisors, f j :=
    hf_mult.prodPrimeFactors_one_add_of_squarefree hd_sq
  have hrhs : (∑ j ∈ d.divisors, f j) = ∑ j ∈ d.divisors, recipExcess D j := by
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    change (if j = 0 then 0 else recipExcess D j) = recipExcess D j
    exact ite_eq_right (Nat.pos_of_mem_divisors hj).ne'
  have hlhs : (normDensity D d)⁻¹ = ∏ p ∈ d.primeFactors, (1 + f p) := by
    rw [sub_normDensity_eq_prod_primeFactors D hd_sq hdP, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp ↦ ?_)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∣ P := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdP
    have hgp_ne : D.g p ≠ 0 := (D.prime_pos hp_prime hpP).ne'
    have hfp : f p = (D.g 1 - D.g p) / D.g p := by
      change (if p = 0 then 0 else recipExcess D p) = (D.g 1 - D.g p) / D.g p
      rw [ite_eq_right hp_prime.ne_zero, sub_recipExcess_eq, hp_prime.primeFactors,
        Finset.prod_singleton]
    rw [hfp, sub_normDensity_eq, inv_div]
    field_simp [hgp_ne]
    ring
  rw [hlhs, hprod_sum, hrhs]

private lemma sub_normDensity_mul_recipExcess_inv {P d : ℕ} (D : SelbergDensity P)
    (hd_sq : Squarefree d) (hdP : d ∣ P) :
    (normDensity D d * recipExcess D d)⁻¹ = ∑ k ∈ d.divisors, (recipExcess D k)⁻¹ := by
  have hd_ne : d ≠ 0 := hd_sq.ne_zero
  rw [mul_inv, sub_normDensity_inv_eq_sum_divisors D hd_sq hdP, Finset.sum_mul]
  refine Finset.sum_bij (fun j _ ↦ d / j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Nat.mem_divisors] at hj ⊢
    exact ⟨Nat.div_dvd_of_dvd hj.1, hd_ne⟩
  · intro j₁ hj₁ j₂ hj₂ h_eq
    rw [Nat.mem_divisors] at hj₁ hj₂
    rw [← Nat.div_div_self hj₁.1 hd_ne, ← Nat.div_div_self hj₂.1 hd_ne, h_eq]
  · intro k hk
    rw [Nat.mem_divisors] at hk
    exact ⟨d / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hk.1, hd_ne⟩,
      Nat.div_div_self hk.1 hd_ne⟩
  · intro j hj
    rw [Nat.mem_divisors] at hj
    have hcop : Nat.Coprime j (d / j) := sub_coprime_div_of_squarefree hd_sq hj.1
    have hmul : j * (d / j) = d := Nat.mul_div_cancel' hj.1
    have hrec_d : recipExcess D d = recipExcess D j * recipExcess D (d / j) := by
      conv_lhs => rw [← hmul]
      exact sub_recipExcess_mul_coprime D hcop
    have hj_pos : 0 < recipExcess D j := sub_recipExcess_pos D (dvd_trans hj.1 hdP)
    have hdiv_pos : 0 < recipExcess D (d / j) :=
      sub_recipExcess_pos D (dvd_trans (Nat.div_dvd_of_dvd hj.1) hdP)
    rw [hrec_d, mul_inv]
    field_simp [hj_pos.ne', hdiv_pos.ne']

/-! ### 1. Selberg's Uniform Weight Bound $|\lambda_d^{\mathrm{opt}}| \le 1$ -/

/-- Factorization of the multiple sub-sum in `selbergOptWeight`: for `d ∈ selbergSupport P z`,
every `r ∈ selbergSupport P z` divisible by `d` has the unique form `r = d * m` with
`m ∈ selbergSupport P (z / d)` coprime to `d` (Friedlander–Iwaniec, *Opera de Cribro*, §7.2). -/
theorem filter_dvd_selbergSupport_sum_eq {P d : ℕ} (D : SelbergDensity P) {z : ℝ}
    (hd : d ∈ selbergSupport P z) :
    (∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹) =
      (recipExcess D d)⁻¹ *
        ∑ m ∈ (selbergSupport P (z / (d : ℝ))).filter (fun m ↦ Nat.Coprime m d),
          (recipExcess D m)⁻¹ := by
  obtain ⟨hz1, _⟩ := sub_le_z_of_mem_selbergSupport hd
  rw [mem_selbergSupport_iff] at hd
  obtain ⟨⟨hd1, _⟩, hd_sq, hdP⟩ := hd
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd1
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hz_nonneg : 0 ≤ z := le_trans zero_le_one hz1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun m _ ↦ d * m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, mem_selbergSupport_iff] at hm
    obtain ⟨⟨⟨hm1, hmz⟩, hm_sq, hmP⟩, hcop_md⟩ := hm
    rw [Finset.mem_filter, mem_selbergSupport_iff]
    refine ⟨⟨⟨?_, ?_⟩, Nat.squarefree_mul_iff.mpr ⟨hcop_md.symm, hd_sq, hm_sq⟩,
      hcop_md.symm.mul_dvd_of_dvd_of_dvd hdP hmP⟩, dvd_mul_right d m⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd_pos.ne' (Nat.one_le_iff_ne_zero.mp hm1))
    · have hm_real : (m : ℝ) ≤ z / (d : ℝ) :=
        le_trans (by exact_mod_cast hmz) (Nat.floor_le (div_nonneg hz_nonneg hd_real_pos.le))
      have hdm_real : ((d * m : ℕ) : ℝ) ≤ z := by
        push_cast
        calc
          (d : ℝ) * (m : ℝ) ≤ (d : ℝ) * (z / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_real hd_real_pos.le
          _ = z := mul_div_cancel₀ z hd_real_pos.ne'
      exact Nat.le_floor hdm_real
  · intro m₁ _ m₂ _ h_eq
    exact Nat.mul_left_cancel hd_pos h_eq
  · intro r hr
    rw [Finset.mem_filter, mem_selbergSupport_iff] at hr
    obtain ⟨⟨⟨hr1, hrz⟩, hr_sq, hrP⟩, hdr⟩ := hr
    refine ⟨r / d, ?_, Nat.mul_div_cancel' hdr⟩
    have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
    have hr_sq' : Squarefree (d * (r / d)) := hmul.symm ▸ hr_sq
    rw [Nat.squarefree_mul_iff] at hr_sq'
    rw [Finset.mem_filter, mem_selbergSupport_iff]
    refine ⟨⟨⟨?_, ?_⟩, hr_sq'.2.2, dvd_of_mul_left_dvd (hmul.symm ▸ hrP)⟩, hr_sq'.1.symm⟩
    · by_contra hm0
      push Not at hm0
      rw [Nat.lt_one_iff.mp hm0, mul_zero] at hmul
      omega
    · have hr_real : (r : ℝ) ≤ z := le_trans (by exact_mod_cast hrz) (Nat.floor_le hz_nonneg)
      have hdiv_real : ((r / d : ℕ) : ℝ) ≤ z / (d : ℝ) := by
        rw [le_div_iff₀' hd_real_pos]
        exact_mod_cast (hmul.symm ▸ hr_real : ((d * (r / d) : ℕ) : ℝ) ≤ z)
      exact Nat.le_floor hdiv_real
  · intro m hm
    rw [Finset.mem_filter] at hm
    exact (sub_recipExcess_inv_mul_coprime D hm.2.symm).symm

/-- Key sub-sum majorization for Friedlander–Iwaniec Lemma 7.2: for every
`d ∈ selbergSupport P z`, multiplying the multiple sub-sum by `(normDensity D d)⁻¹` never exceeds
the full summatory denominator `selbergSumG P D z`. -/
theorem normDensity_inv_mul_filter_dvd_sum_le {P d : ℕ} (D : SelbergDensity P) {z : ℝ}
    (hd : d ∈ selbergSupport P z) :
    (normDensity D d)⁻¹ *
        (∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹) ≤
      selbergSumG P D z := by
  obtain ⟨hz1, _⟩ := sub_le_z_of_mem_selbergSupport hd
  have hd_iff := mem_selbergSupport_iff.mp hd
  obtain ⟨⟨hd1, _⟩, hd_sq, hdP⟩ := hd_iff
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd1
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hz_nonneg : 0 ≤ z := le_trans zero_le_one hz1
  let M : Finset ℕ := (selbergSupport P (z / (d : ℝ))).filter (fun m ↦ Nat.Coprime m d)
  have h_expand :
      (normDensity D d)⁻¹ *
          (∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹) =
        ∑ p ∈ d.divisors ×ˢ M, (recipExcess D (p.1 * p.2))⁻¹ := by
    rw [filter_dvd_selbergSupport_sum_eq D hd, ← mul_assoc, ← mul_inv,
      sub_normDensity_mul_recipExcess_inv D hd_sq hdP, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp
    exact (sub_recipExcess_inv_mul_coprime D (hp.2.2.symm.coprime_dvd_left hp.1.1)).symm
  rw [h_expand, sub_selbergSumG_eq]
  have h_inj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) ↑(d.divisors ×ˢ M) := by
    intro p₁ hp₁ p₂ hp₂ hmul_eq
    dsimp only at hmul_eq
    rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp₁ hp₂
    have hgcd : ∀ k m : ℕ, k ∣ d → Nat.Coprime m d → Nat.gcd (k * m) d = k := by
      intro k m hkd hcop_md
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right k m) hkd)
      have hg_d : Nat.gcd (k * m) d ∣ d := Nat.gcd_dvd_right (k * m) d
      have hg_mk : Nat.gcd (k * m) d ∣ m * k := mul_comm k m ▸ Nat.gcd_dvd_left (k * m) d
      exact (hcop_md.symm.coprime_dvd_left hg_d).dvd_of_dvd_mul_left hg_mk
    have hk_eq : p₁.1 = p₂.1 := by
      calc
        p₁.1 = Nat.gcd (p₁.1 * p₁.2) d := (hgcd p₁.1 p₁.2 hp₁.1.1 hp₁.2.2).symm
        _ = Nat.gcd (p₂.1 * p₂.2) d := by rw [hmul_eq]
        _ = p₂.1 := hgcd p₂.1 p₂.2 hp₂.1.1 hp₂.2.2
    have hm_eq : p₁.2 = p₂.2 := by
      apply Nat.mul_left_cancel (Nat.pos_of_dvd_of_pos hp₁.1.1 hd_pos)
      rw [hmul_eq, hk_eq]
    exact Prod.ext hk_eq hm_eq
  rw [← Finset.sum_image (f := fun r ↦ (recipExcess D r)⁻¹) h_inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨⟨k, m⟩, hp, rfl⟩ := hr
    rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter, mem_selbergSupport_iff] at hp
    obtain ⟨⟨hkd, _⟩, ⟨⟨hm1, hmz⟩, hm_sq, hmP⟩, hcop_md⟩ := hp
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd hd_pos
    have hcop_km : Nat.Coprime k m := hcop_md.symm.coprime_dvd_left hkd
    rw [mem_selbergSupport_iff]
    refine ⟨⟨?_, ?_⟩,
      Nat.squarefree_mul_iff.mpr ⟨hcop_km, hd_sq.squarefree_of_dvd hkd, hm_sq⟩,
      hcop_km.mul_dvd_of_dvd_of_dvd (dvd_trans hkd hdP) hmP⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk_pos.ne' (Nat.one_le_iff_ne_zero.mp hm1))
    · have hm_real : (m : ℝ) ≤ z / (d : ℝ) :=
        le_trans (by exact_mod_cast hmz) (Nat.floor_le (div_nonneg hz_nonneg hd_real_pos.le))
      have hkm_real : ((k * m : ℕ) : ℝ) ≤ z := by
        push_cast
        calc
          (k : ℝ) * (m : ℝ) ≤ (d : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hd_pos hkd)
              (Nat.cast_nonneg m)
          _ ≤ (d : ℝ) * (z / (d : ℝ)) := mul_le_mul_of_nonneg_left hm_real hd_real_pos.le
          _ = z := mul_div_cancel₀ z hd_real_pos.ne'
      exact Nat.le_floor hkm_real
  · intro r hr _
    exact inv_nonneg.mpr (le_of_lt (sub_recipExcess_pos D (mem_selbergSupport_iff.mp hr).2.2))

/-- **Selberg's Uniform Weight Bound** (Friedlander–Iwaniec, *Opera de Cribro*, Lemma 7.2):
for every sifting modulus `P : ℕ`, Selberg density `D : SelbergDensity P`, truncation level
`z : ℝ`, and integer `d : ℕ`, the optimal Selberg weight satisfies
`|selbergOptWeight P D z d| ≤ 1`. -/
theorem abs_selbergOptWeight_le_one (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    |selbergOptWeight P D z d| ≤ 1 := by
  rw [sub_selbergOptWeight_eq]
  split_ifs with hd
  · obtain ⟨hz1, _⟩ := sub_le_z_of_mem_selbergSupport hd
    obtain ⟨_, hd_sq, hdP⟩ := mem_selbergSupport_iff.mp hd
    have hmu_abs : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd_sq
    have hnorm_pos : 0 < normDensity D d := sub_normDensity_pos D hd_sq hdP
    have hG_pos : 0 < selbergSumG P D z := sub_selbergSumG_pos D hz1
    have hsum_nonneg :
        0 ≤ ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹ := by
      refine Finset.sum_nonneg (fun r hr ↦ ?_)
      rw [Finset.mem_filter, mem_selbergSupport_iff] at hr
      exact inv_nonneg.mpr (le_of_lt (sub_recipExcess_pos D hr.1.2.2))
    rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hnorm_pos hG_pos),
      abs_of_nonneg hsum_nonneg]
    have h_rewrite :
        1 / (normDensity D d * selbergSumG P D z) *
            (∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹) =
          ((normDensity D d)⁻¹ *
            ∑ r ∈ (selbergSupport P z).filter (fun r ↦ d ∣ r), (recipExcess D r)⁻¹) /
            selbergSumG P D z := by
      field_simp [hnorm_pos.ne', hG_pos.ne']
    rw [h_rewrite]
    exact (div_le_one hG_pos).mpr (normDensity_inv_mul_filter_dvd_sum_le D hd)
  · rw [abs_zero]
    exact zero_le_one

/-- Two-sided interval bound `-1 ≤ selbergOptWeight P D z d ≤ 1` deduced from
`abs_selbergOptWeight_le_one`. -/
theorem selbergOptWeight_mem_Icc (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    -1 ≤ selbergOptWeight P D z d ∧ selbergOptWeight P D z d ≤ 1 :=
  abs_le.mp (abs_selbergOptWeight_le_one P D z d)

/-- Pointwise square bound `selbergOptWeight P D z d ^ 2 ≤ 1`. -/
theorem sq_selbergOptWeight_le_one (P : ℕ) (D : SelbergDensity P) (z : ℝ) (d : ℕ) :
    selbergOptWeight P D z d ^ 2 ≤ 1 := by
  rw [← sq_abs]
  have habs : |selbergOptWeight P D z d| ≤ 1 := abs_selbergOptWeight_le_one P D z d
  nlinarith [abs_nonneg (selbergOptWeight P D z d)]

/-! ### 2. General Selberg $\Lambda^2$ Sieve Upper Bound and Diagonal Evaluation -/

private lemma sub_lcm_normDensity_eq {P d₁ d₂ : ℕ} (D : SelbergDensity P) {z : ℝ}
    (hd₁ : d₁ ∈ selbergSupport P z) (hd₂ : d₂ ∈ selbergSupport P z) :
    D.g (Nat.lcm d₁ d₂) / D.g 1 =
      normDensity D d₁ * normDensity D d₂ *
        ∑ r ∈ (selbergSupport P z).filter (fun r ↦ r ∣ d₁ ∧ r ∣ d₂), recipExcess D r := by
  rw [mem_selbergSupport_iff] at hd₁ hd₂
  obtain ⟨⟨hd₁_1, hd₁_z⟩, hd₁_sq, hd₁P⟩ := hd₁
  obtain ⟨_, hd₂_sq, hd₂P⟩ := hd₂
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le Nat.zero_lt_one hd₁_1
  set g := Nat.gcd d₁ d₂
  have hg_dvd₁ : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
  have hg_dvd₂ : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd₁ hd₁_pos
  have hg_sq : Squarefree g := hd₁_sq.squarefree_of_dvd hg_dvd₁
  have hgP : g ∣ P := dvd_trans hg_dvd₁ hd₁P
  set a := d₁ / g
  set b := d₂ / g
  have hga : g * a = d₁ := Nat.mul_div_cancel' hg_dvd₁
  have hgb : g * b = d₂ := Nat.mul_div_cancel' hg_dvd₂
  have hcop_ga : Nat.Coprime g a := sub_coprime_div_of_squarefree hd₁_sq hg_dvd₁
  have ha_sq : Squarefree a := hd₁_sq.squarefree_of_dvd ⟨g, by rw [mul_comm, hga]⟩
  have haP : a ∣ P := dvd_trans ⟨g, by rw [mul_comm, hga]⟩ hd₁P
  have hcop_ab : Nat.Coprime a b := by
    apply Nat.mul_left_cancel hg_pos
    rw [← Nat.gcd_mul_left, hga, hgb, mul_one]
  have hcop_ad₂ : Nat.Coprime a d₂ := hgb ▸ hcop_ga.symm.mul_right hcop_ab
  have hlcm_eq : Nat.lcm d₁ d₂ = a * d₂ := by
    apply Nat.mul_left_cancel hg_pos
    calc
      g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
      _ = (g * a) * d₂ := by rw [hga]
      _ = g * (a * d₂) := mul_assoc g a d₂
  have hnorm_d₁ : normDensity D d₁ = normDensity D g * normDensity D a := by
    conv_lhs => rw [← hga]
    exact sub_normDensity_mul_coprime D hg_sq ha_sq hgP haP hcop_ga
  have hnorm_lcm : normDensity D (Nat.lcm d₁ d₂) = normDensity D a * normDensity D d₂ := by
    rw [hlcm_eq]
    exact sub_normDensity_mul_coprime D ha_sq hd₂_sq haP hd₂P hcop_ad₂
  have hg_norm_pos : 0 < normDensity D g := sub_normDensity_pos D hg_sq hgP
  have h_ratio :
      D.g (Nat.lcm d₁ d₂) / D.g 1 =
        normDensity D d₁ * normDensity D d₂ * (normDensity D g)⁻¹ := by
    rw [← sub_normDensity_eq, hnorm_lcm, hnorm_d₁]
    field_simp [hg_norm_pos.ne']
  have h_div_eq :
      g.divisors = (selbergSupport P z).filter (fun r ↦ r ∣ d₁ ∧ r ∣ d₂) := by
    ext r
    rw [Nat.mem_divisors, Finset.mem_filter, mem_selbergSupport_iff]
    constructor
    · rintro ⟨hrg, _⟩
      have hrd₁ : r ∣ d₁ := dvd_trans hrg hg_dvd₁
      have hrd₂ : r ∣ d₂ := dvd_trans hrg hg_dvd₂
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hrg hg_pos, le_trans (Nat.le_of_dvd hd₁_pos hrd₁) hd₁_z⟩,
        hd₁_sq.squarefree_of_dvd hrd₁, dvd_trans hrd₁ hd₁P⟩, hrd₁, hrd₂⟩
    · rintro ⟨_, hrd₁, hrd₂⟩
      exact ⟨Nat.dvd_gcd hrd₁ hrd₂, hg_pos.ne'⟩
  rw [h_ratio, sub_normDensity_inv_eq_sum_divisors D hg_sq hgP, h_div_eq]

private lemma sub_quadForm_eq_sum_sq (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    selbergQuadForm P D z lam =
      ∑ r ∈ selbergSupport P z,
        recipExcess D r *
          (∑ d ∈ (selbergSupport P z).filter (fun d ↦ r ∣ d), lam d * normDensity D d) ^ 2 := by
  let S := selbergSupport P z
  let w : ℕ → ℝ := fun d ↦ lam d * normDensity D d
  rw [sub_selbergQuadForm_eq]
  calc
    (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * (D.g (Nat.lcm d₁ d₂) / D.g 1))
        = ∑ d₁ ∈ S, ∑ r ∈ S, ∑ d₂ ∈ S,
            if r ∣ d₁ ∧ r ∣ d₂ then recipExcess D r * (w d₁ * w d₂) else 0 := by
          refine Finset.sum_congr rfl (fun d₁ hd₁ ↦ ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun d₂ hd₂ ↦ ?_)
          rw [sub_lcm_normDensity_eq D hd₁ hd₂, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun r _ ↦ ?_)
          split_ifs
          · dsimp only [w]
            ring
          · rfl
    _ = ∑ r ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if r ∣ d₁ ∧ r ∣ d₂ then recipExcess D r * (w d₁ * w d₂) else 0 := Finset.sum_comm
    _ = ∑ r ∈ S, recipExcess D r * (∑ d ∈ S.filter (fun d ↦ r ∣ d), w d) ^ 2 := by
          refine Finset.sum_congr rfl (fun r _ ↦ ?_)
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun d₁ _ ↦ ?_)
          by_cases h1 : r ∣ d₁
          · rw [ite_eq_left h1, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun d₂ _ ↦ ?_)
            by_cases h2 : r ∣ d₂
            · simp [h1, h2]
            · simp [h1, h2]
          · rw [ite_eq_right h1]
            exact Finset.sum_eq_zero (fun d₂ _ ↦ ite_eq_right (fun h ↦ h1 h.1))

private lemma sub_moebius_interval_sum {r s : ℕ} (hs_sq : Squarefree s) (hrs : r ∣ s) :
    (∑ d ∈ s.divisors.filter (fun d ↦ r ∣ d), (ArithmeticFunction.moebius d : ℝ)) =
      if s = r then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  have hs_ne : s ≠ 0 := hs_sq.ne_zero
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrs (Nat.pos_of_ne_zero hs_ne)
  set m := s / r
  have hrm : r * m = s := Nat.mul_div_cancel' hrs
  have hcop_rm : Nat.Coprime r m := sub_coprime_div_of_squarefree hs_sq hrs
  have h_bij :
      (∑ d ∈ s.divisors.filter (fun d ↦ r ∣ d), (ArithmeticFunction.moebius d : ℝ)) =
        (ArithmeticFunction.moebius r : ℝ) *
          ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun k _ ↦ r * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Nat.mem_divisors] at hk
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hrm ▸ mul_dvd_mul_left r hk.1, hs_ne⟩, dvd_mul_right r k⟩
    · intro k₁ _ k₂ _ h_eq
      exact Nat.mul_left_cancel hr_pos h_eq
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hds, _⟩, hrd⟩ := hd
      refine ⟨d / r, ?_, Nat.mul_div_cancel' hrd⟩
      have hd_eq : r * (d / r) = d := Nat.mul_div_cancel' hrd
      rw [Nat.mem_divisors]
      refine ⟨?_, fun hm0 ↦ hs_ne (by rw [← hrm, hm0, mul_zero])⟩
      apply (Nat.mul_dvd_mul_iff_left hr_pos).mp
      rw [hd_eq, hrm]
      exact hds
    · intro k hk
      rw [Nat.mem_divisors] at hk
      have hcop_rk : Nat.Coprime r k := hcop_rm.coprime_dvd_right hk.1
      have hmult := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk
      exact_mod_cast hmult.symm
  have h_zeta :
      (∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) = if m = 1 then 1 else 0 := by
    have hconv :=
      congrArg (fun f : ArithmeticFunction ℝ ↦ f m) ArithmeticFunction.coe_moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hconv
    exact hconv
  have hm_iff : m = 1 ↔ s = r := by
    refine ⟨fun hm1 ↦ by rw [← hrm, hm1, mul_one], fun hsr ↦ ?_⟩
    apply Nat.mul_left_cancel hr_pos
    rw [hrm, hsr, mul_one]
  rw [h_bij, h_zeta, if_congr hm_iff rfl rfl]
  split_ifs with hsr
  · rw [mul_one]
  · rw [mul_zero]

private lemma sub_optWeight_one (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergOptWeight P D z 1 = 1 := by
  rw [sub_selbergOptWeight_eq, ite_eq_left (one_mem_selbergSupport P hz)]
  have hG_pos : 0 < selbergSumG P D z := sub_selbergSumG_pos D hz
  have hfilt : (selbergSupport P z).filter (fun r ↦ 1 ∣ r) = selbergSupport P z :=
    Finset.filter_true_of_mem (fun r _ ↦ one_dvd r)
  rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, normDensity_one, one_mul, hfilt,
    ← sub_selbergSumG_eq]
  exact div_mul_cancel₀ 1 hG_pos.ne'

private lemma sub_quadForm_optWeight (P : ℕ) (D : SelbergDensity P) {z : ℝ} (hz : 1 ≤ z) :
    selbergQuadForm P D z (selbergOptWeight P D z) = (selbergSumG P D z)⁻¹ := by
  let S := selbergSupport P z
  have hG_pos : 0 < selbergSumG P D z := sub_selbergSumG_pos D hz
  rw [sub_quadForm_eq_sum_sq]
  have h_coord : ∀ r ∈ S,
      (∑ d ∈ S.filter (fun d ↦ r ∣ d), selbergOptWeight P D z d * normDensity D d) =
        (ArithmeticFunction.moebius r : ℝ) / selbergSumG P D z * (recipExcess D r)⁻¹ := by
    intro r hr
    have h_inner :
        (∑ d ∈ S.filter (fun d ↦ r ∣ d), selbergOptWeight P D z d * normDensity D d) =
          (selbergSumG P D z)⁻¹ *
            ∑ d ∈ S, ∑ s ∈ S,
              if r ∣ d ∧ d ∣ s then
                (ArithmeticFunction.moebius d : ℝ) * (recipExcess D s)⁻¹
              else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun d hd ↦ ?_)
      obtain ⟨_, hd_sq, hdP⟩ := mem_selbergSupport_iff.mp hd
      have hnorm_pos : 0 < normDensity D d := sub_normDensity_pos D hd_sq hdP
      by_cases hrd : r ∣ d
      · rw [ite_eq_left hrd, sub_selbergOptWeight_eq, ite_eq_left hd]
        have h_cancel :
            (ArithmeticFunction.moebius d : ℝ) / (normDensity D d * selbergSumG P D z) *
                (∑ s ∈ S.filter (fun s ↦ d ∣ s), (recipExcess D s)⁻¹) * normDensity D d =
              (selbergSumG P D z)⁻¹ *
                ∑ s ∈ S.filter (fun s ↦ d ∣ s),
                  (ArithmeticFunction.moebius d : ℝ) * (recipExcess D s)⁻¹ := by
          rw [← Finset.mul_sum]
          field_simp [hnorm_pos.ne', hG_pos.ne']
        rw [h_cancel, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl (fun s _ ↦ ?_)
        by_cases hds : d ∣ s
        · simp [hrd, hds]
        · simp [hrd, hds]
      · rw [ite_eq_right hrd]
        symm
        rw [mul_eq_zero]
        exact Or.inr (Finset.sum_eq_zero (fun s _ ↦ ite_eq_right (fun h ↦ hrd h.1)))
    rw [h_inner, Finset.sum_comm]
    have h_swap :
        (∑ s ∈ S, ∑ d ∈ S,
            if r ∣ d ∧ d ∣ s then
              (ArithmeticFunction.moebius d : ℝ) * (recipExcess D s)⁻¹
            else 0) =
          ∑ s ∈ S,
            if s = r then (ArithmeticFunction.moebius r : ℝ) * (recipExcess D r)⁻¹ else 0 := by
      refine Finset.sum_congr rfl (fun s hs ↦ ?_)
      obtain ⟨⟨hs1, hsz⟩, hs_sq, hsP⟩ := mem_selbergSupport_iff.mp hs
      have hs_pos : 0 < s := lt_of_lt_of_le Nat.zero_lt_one hs1
      by_cases hrs : r ∣ s
      · have h_dom : S.filter (fun d ↦ r ∣ d ∧ d ∣ s) = s.divisors.filter (fun d ↦ r ∣ d) := by
          ext d
          rw [Finset.mem_filter, Finset.mem_filter, mem_selbergSupport_iff, Nat.mem_divisors]
          refine ⟨fun ⟨_, hrd, hds⟩ ↦ ⟨⟨hds, hs_pos.ne'⟩, hrd⟩, fun ⟨⟨hds, _⟩, hrd⟩ ↦ ?_⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hds hs_pos, le_trans (Nat.le_of_dvd hs_pos hds) hsz⟩,
            hs_sq.squarefree_of_dvd hds, dvd_trans hds hsP⟩, hrd, hds⟩
        rw [← Finset.sum_filter, h_dom, ← Finset.sum_mul, sub_moebius_interval_sum hs_sq hrs]
        split_ifs with hsr
        · subst hsr
          rfl
        · rw [zero_mul]
      · rw [ite_eq_right (fun h_eq : s = r ↦ hrs (h_eq ▸ dvd_rfl))]
        exact Finset.sum_eq_zero (fun d _ ↦ ite_eq_right (fun ⟨hrd, hds⟩ ↦ hrs (dvd_trans hrd hds)))
    rw [h_swap, Finset.sum_ite_eq' S r, ite_eq_left hr]
    ring
  have h_terms :
      (∑ r ∈ S,
          recipExcess D r *
            (∑ d ∈ S.filter (fun d ↦ r ∣ d), selbergOptWeight P D z d * normDensity D d) ^ 2) =
        ∑ r ∈ S, (recipExcess D r)⁻¹ / selbergSumG P D z ^ 2 := by
    refine Finset.sum_congr rfl (fun r hr ↦ ?_)
    rw [h_coord r hr]
    obtain ⟨_, hr_sq, hrP⟩ := mem_selbergSupport_iff.mp hr
    have hmu_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr_sq
    have hrec_pos : 0 < recipExcess D r := sub_recipExcess_pos D hrP
    calc
      recipExcess D r *
          ((ArithmeticFunction.moebius r : ℝ) / selbergSumG P D z * (recipExcess D r)⁻¹) ^ 2 =
        (ArithmeticFunction.moebius r : ℝ) ^ 2 *
          (recipExcess D r * (recipExcess D r)⁻¹ ^ 2) / selbergSumG P D z ^ 2 := by ring
      _ = (recipExcess D r)⁻¹ / selbergSumG P D z ^ 2 := by
        rw [hmu_sq, one_mul]
        field_simp [hrec_pos.ne', hG_pos.ne']
  rw [h_terms, ← Finset.sum_div, ← sub_selbergSumG_eq]
  field_simp [hG_pos.ne']

/-- Pointwise Selberg majorant evaluation on unsifted integers: whenever `1 ≤ z`, `lam 1 = 1`, and
`Nat.Coprime n P`, only `d = 1` divides both `n` and `P` in `selbergSupport P z`, so the squared
divisor sum equals `1`. -/
theorem sq_sum_selbergSupport_dvd_of_coprime {P n : ℕ} {z : ℝ} {lam : ℕ → ℝ}
    (hz : 1 ≤ z) (hlam1 : lam 1 = 1) (hcop : Nat.Coprime n P) :
    (∑ d ∈ (selbergSupport P z).filter (fun d ↦ d ∣ n), lam d) ^ 2 = 1 := by
  have hsingleton : (selbergSupport P z).filter (fun d ↦ d ∣ n) = {1} := by
    ext d
    rw [Finset.mem_filter, Finset.mem_singleton, mem_selbergSupport_iff]
    constructor
    · rintro ⟨⟨_, _, hdP⟩, hdn⟩
      have hd_gcd : d ∣ Nat.gcd n P := Nat.dvd_gcd hdn hdP
      rw [hcop.gcd_eq_one] at hd_gcd
      exact Nat.eq_one_of_dvd_one hd_gcd
    · rintro rfl
      exact ⟨mem_selbergSupport_iff.mp (one_mem_selbergSupport P hz), one_dvd n⟩
  rw [hsingleton, Finset.sum_singleton, hlam1, one_pow]

/-- Pointwise Selberg $\Lambda^2$ majorization: for nonnegative weights `a` on `S`, truncation
`1 ≤ z`, and any normalized weight function `lam` (`lam 1 = 1`), `siftedWeightSum S a P` is
bounded above by the `a`-weighted sum of squared divisor sums over all `n ∈ S`. -/
theorem siftedWeightSum_le_weighted_sq_sum (S : Finset ℕ) {a : ℕ → ℝ} (P : ℕ) {z : ℝ}
    {lam : ℕ → ℝ} (ha : ∀ n ∈ S, 0 ≤ a n) (hz : 1 ≤ z) (hlam1 : lam 1 = 1) :
    siftedWeightSum S a P ≤
      ∑ n ∈ S, a n * (∑ d ∈ (selbergSupport P z).filter (fun d ↦ d ∣ n), lam d) ^ 2 := by
  rw [sub_siftedWeightSum_eq]
  have h_eq :
      (∑ n ∈ S.filter (fun n ↦ Nat.Coprime n P), a n) =
        ∑ n ∈ S.filter (fun n ↦ Nat.Coprime n P),
          a n * (∑ d ∈ (selbergSupport P z).filter (fun d ↦ d ∣ n), lam d) ^ 2 := by
    refine Finset.sum_congr rfl (fun n hn ↦ ?_)
    rw [Finset.mem_filter] at hn
    rw [sq_sum_selbergSupport_dvd_of_coprime hz hlam1 hn.2, mul_one]
  rw [h_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun n hn _ ↦ ?_)
  exact mul_nonneg (ha n hn) (sq_nonneg _)

/-- Exact algebraic expansion of the weighted squared Selberg divisor sum into the main term
`D.g 1 * X * selbergQuadForm P D z lam` plus the bilinear level-distribution remainder sum. -/
theorem weighted_sq_sum_eq_quadForm_add_remainder (S : Finset ℕ) (a : ℕ → ℝ) (X : ℝ)
    (P : ℕ) (D : SelbergDensity P) (z : ℝ) (lam : ℕ → ℝ) :
    (∑ n ∈ S, a n * (∑ d ∈ (selbergSupport P z).filter (fun d ↦ d ∣ n), lam d) ^ 2) =
      D.g 1 * X * selbergQuadForm P D z lam +
        ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          lam d₁ * lam d₂ * sieveRemainder S a X D.g (Nat.lcm d₁ d₂) := by
  let T := selbergSupport P z
  have h_expand_n :
      (∑ n ∈ S, a n * (∑ d ∈ T.filter (fun d ↦ d ∣ n), lam d) ^ 2) =
        ∑ n ∈ S, ∑ d₁ ∈ T, ∑ d₂ ∈ T,
          if Nat.lcm d₁ d₂ ∣ n then a n * (lam d₁ * lam d₂) else 0 := by
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d₁ _ ↦ ?_)
    by_cases hd₁ : d₁ ∣ n
    · rw [ite_eq_left hd₁, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun d₂ _ ↦ ?_)
      by_cases hd₂ : d₂ ∣ n
      · rw [ite_eq_left hd₂, ite_eq_left (Nat.lcm_dvd hd₁ hd₂)]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ n := fun h ↦ hd₂ (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h)
        rw [ite_eq_right hd₂, ite_eq_right hlcm]
    · rw [ite_eq_right hd₁]
      symm
      exact Finset.sum_eq_zero (fun d₂ _ ↦
        ite_eq_right (fun hlcm ↦ hd₁ (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hlcm)))
  have h_swap :
      (∑ n ∈ S, ∑ d₁ ∈ T, ∑ d₂ ∈ T,
          if Nat.lcm d₁ d₂ ∣ n then a n * (lam d₁ * lam d₂) else 0) =
        ∑ d₁ ∈ T, ∑ d₂ ∈ T, lam d₁ * lam d₂ * divisorMultiplesSum S a (Nat.lcm d₁ d₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d₁ _ ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d₂ _ ↦ ?_)
    rw [sub_divisorMultiplesSum_eq, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    split_ifs
    · ring
    · rfl
  rw [h_expand_n, h_swap, sub_selbergQuadForm_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d₁ _ ↦ ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d₂ _ ↦ ?_)
  rw [sub_sieveRemainder_eq]
  have hg1 : D.g 1 ≠ 0 := D.g_one_pos.ne'
  field_simp [hg1]
  ring

/-- General Selberg $\Lambda^2$ sieve upper bound for any normalized sieve weights `lam 1 = 1`
(Friedlander–Iwaniec, *Opera de Cribro*, §7.1). -/
theorem siftedWeightSum_le_quadForm_add_remainder (S : Finset ℕ) {a : ℕ → ℝ} (X : ℝ)
    (P : ℕ) (D : SelbergDensity P) {z : ℝ} {lam : ℕ → ℝ}
    (ha : ∀ n ∈ S, 0 ≤ a n) (hz : 1 ≤ z) (hlam1 : lam 1 = 1) :
    siftedWeightSum S a P ≤
      D.g 1 * X * selbergQuadForm P D z lam +
        ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          lam d₁ * lam d₂ * sieveRemainder S a X D.g (Nat.lcm d₁ d₂) := by
  rw [← weighted_sq_sum_eq_quadForm_add_remainder S a X P D z lam]
  exact siftedWeightSum_le_weighted_sq_sum S P ha hz hlam1

/-- **Selberg's $\Lambda^2$ Sieve Upper Bound** (Friedlander–Iwaniec, *Opera de Cribro*,
Theorem 7.1): specializing to `selbergOptWeight P D z` and applying the uniform bound
`|selbergOptWeight P D z d| ≤ 1` bounds `siftedWeightSum S a P` by `D.g 1 * X / selbergSumG P D z`
plus the double sum of `|sieveRemainder S a X D.g (Nat.lcm d₁ d₂)|`. -/
theorem selberg_lambda_sq_sieve_bound (S : Finset ℕ) {a : ℕ → ℝ} (X : ℝ)
    (P : ℕ) (D : SelbergDensity P) {z : ℝ}
    (ha : ∀ n ∈ S, 0 ≤ a n) (hz : 1 ≤ z) :
    siftedWeightSum S a P ≤
      D.g 1 * X / selbergSumG P D z +
        ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)| := by
  let lam := selbergOptWeight P D z
  have h_base := siftedWeightSum_le_quadForm_add_remainder S X P D ha hz (sub_optWeight_one P D hz)
  have h_quad : D.g 1 * X * selbergQuadForm P D z lam = D.g 1 * X / selbergSumG P D z := by
    rw [sub_quadForm_optWeight P D hz, div_eq_mul_inv]
  have h_rem :
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          lam d₁ * lam d₂ * sieveRemainder S a X D.g (Nat.lcm d₁ d₂)) ≤
        ∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)| := by
    refine Finset.sum_le_sum (fun d₁ _ ↦ Finset.sum_le_sum (fun d₂ _ ↦ ?_))
    have hprod_le : |lam d₁| * |lam d₂| ≤ 1 := by
      simpa using mul_le_mul (abs_selbergOptWeight_le_one P D z d₁)
        (abs_selbergOptWeight_le_one P D z d₂) (abs_nonneg _) zero_le_one
    calc
      lam d₁ * lam d₂ * sieveRemainder S a X D.g (Nat.lcm d₁ d₂)
          ≤ |lam d₁ * lam d₂ * sieveRemainder S a X D.g (Nat.lcm d₁ d₂)| := le_abs_self _
      _ = (|lam d₁| * |lam d₂|) * |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)| :=
          mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
      _ = |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)| := one_mul _
  linarith

/-- Uniform remainder specialization of `selberg_lambda_sq_sieve_bound`: when every pairwise least
common multiple in `selbergSupport P z` has remainder bounded in magnitude by `R`, the total
remainder error is at most `R * ((selbergSupport P z).card : ℝ) ^ 2`. -/
theorem selberg_lambda_sq_sieve_bound_of_remainder_le (S : Finset ℕ) {a : ℕ → ℝ} (X : ℝ)
    (P : ℕ) (D : SelbergDensity P) {z R : ℝ}
    (ha : ∀ n ∈ S, 0 ≤ a n) (hz : 1 ≤ z)
    (hR : ∀ d₁ ∈ selbergSupport P z, ∀ d₂ ∈ selbergSupport P z,
      |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)| ≤ R) :
    siftedWeightSum S a P ≤
      D.g 1 * X / selbergSumG P D z + R * ((selbergSupport P z).card : ℝ) ^ 2 := by
  have h_base := selberg_lambda_sq_sieve_bound S X P D ha hz
  have h_sum :
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)|) ≤
        R * ((selbergSupport P z).card : ℝ) ^ 2 := by
    calc
      (∑ d₁ ∈ selbergSupport P z, ∑ d₂ ∈ selbergSupport P z,
          |sieveRemainder S a X D.g (Nat.lcm d₁ d₂)|)
          ≤ ∑ _d₁ ∈ selbergSupport P z, ∑ _d₂ ∈ selbergSupport P z, R :=
            Finset.sum_le_sum (fun d₁ hd₁ ↦ Finset.sum_le_sum (fun d₂ hd₂ ↦ hR d₁ hd₁ d₂ hd₂))
      _ = R * ((selbergSupport P z).card : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

/-! ### 3. Linear-Sieve Interval Specialization (`|r_d| ≤ 1`) -/

/-- Exact evaluation of `divisorMultiplesSum` on an integer interval `Finset.Ioc M (M + N)` with
unit weights `a ≡ 1` at any positive modulus `d ≥ 1`. -/
theorem divisorMultiplesSum_Ioc_const_one (M N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    divisorMultiplesSum (Finset.Ioc M (M + N)) (fun _ ↦ (1 : ℝ)) d =
      (((M + N) / d - M / d : ℕ) : ℝ) := by
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
  rw [sub_divisorMultiplesSum_eq]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Nat.card_Ioc (M / d) ((M + N) / d)]
  symm
  refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
    · have hdiv_mod : d * (M / d) + M % d = M := Nat.div_add_mod M d
      have hmod_lt : M % d < d := Nat.mod_lt M hd_pos
      have hmul_le : d * (M / d + 1) ≤ d * k := Nat.mul_le_mul_left d hk.1
      rw [mul_add, mul_one] at hmul_le
      omega
    · have hkd : k * d ≤ M + N := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
      rwa [mul_comm] at hkd
  · intro k₁ _ k₂ _ h_eq
    exact Nat.mul_left_cancel hd_pos h_eq
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn_gt, hn_le⟩, hdn⟩ := hn
    refine ⟨n / d, ?_, Nat.mul_div_cancel' hdn⟩
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    rw [Finset.mem_Ioc]
    refine ⟨?_, Nat.div_le_div_right hn_le⟩
    by_contra hle
    push Not at hle
    have h_upper : d * (n / d) ≤ d * (M / d) := Nat.mul_le_mul_left d hle
    have h_dm : d * (M / d) ≤ M := Nat.mul_div_le M d
    omega

/-- Bounded-multiplicative remainder estimate `|r_d| ≤ 1` for unit-weighted sifting of the integer
interval `Finset.Ioc M (M + N)` at scale `X = N` with `reciprocalSieveDensity P` and `d ≥ 1`. -/
theorem abs_sieveRemainder_Ioc_reciprocal_le_one (P M N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |sieveRemainder (Finset.Ioc M (M + N)) (fun _ ↦ (1 : ℝ)) (N : ℝ)
        (reciprocalSieveDensity P).g d| ≤ 1 := by
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rw [sub_sieveRemainder_eq, divisorMultiplesSum_Ioc_const_one M N hd,
    reciprocalSieveDensity_apply]
  have hq_le : M / d ≤ (M + N) / d := Nat.div_le_div_right (Nat.le_add_right M N)
  have h_div1 : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have h_div2 : d * ((M + N) / d) + (M + N) % d = M + N := Nat.div_add_mod (M + N) d
  have hr1_lt : ((M % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt M hd_pos
  have hr2_lt : (((M + N) % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt (M + N) hd_pos
  have hr1_nonneg : (0 : ℝ) ≤ ((M % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr2_nonneg : (0 : ℝ) ≤ (((M + N) % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_cast_sub :
      (((M + N) / d - M / d : ℕ) : ℝ) = (((M + N) / d : ℕ) : ℝ) - ((M / d : ℕ) : ℝ) :=
    Nat.cast_sub hq_le
  have h_lin :
      (d : ℝ) * ((((M + N) / d : ℕ) : ℝ) - ((M / d : ℕ) : ℝ)) +
          (((M + N) % d : ℕ) : ℝ) - ((M % d : ℕ) : ℝ) = (N : ℝ) := by
    have h1_r : (d : ℝ) * ((M / d : ℕ) : ℝ) + ((M % d : ℕ) : ℝ) = (M : ℝ) := by
      exact_mod_cast h_div1
    have h2_r : (d : ℝ) * (((M + N) / d : ℕ) : ℝ) + (((M + N) % d : ℕ) : ℝ) =
        (M : ℝ) + (N : ℝ) := by
      exact_mod_cast h_div2
    linarith
  have h_rem_eq :
      (((M + N) / d - M / d : ℕ) : ℝ) - (N : ℝ) * (d : ℝ)⁻¹ =
        (((M % d : ℕ) : ℝ) - (((M + N) % d : ℕ) : ℝ)) / (d : ℝ) := by
    rw [h_cast_sub]
    field_simp [hd_real_pos.ne']
    linarith
  rw [h_rem_eq, abs_div, abs_of_pos hd_real_pos, div_le_one hd_real_pos, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Classical Selberg interval sieve bound with support-cardinality error
`((selbergSupport P z).card : ℝ) ^ 2` on `Finset.Ioc M (M + N)`. -/
theorem siftedWeightSum_Ioc_le_card_sq (P M N : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    siftedWeightSum (Finset.Ioc M (M + N)) (fun _ ↦ (1 : ℝ)) P ≤
      (N : ℝ) / selbergSumG P (reciprocalSieveDensity P) z +
        ((selbergSupport P z).card : ℝ) ^ 2 := by
  have h := selberg_lambda_sq_sieve_bound_of_remainder_le
    (Finset.Ioc M (M + N)) (N : ℝ) P (reciprocalSieveDensity P)
    (R := 1) (fun _ _ ↦ zero_le_one) hz ?_
  · rw [reciprocalSieveDensity_apply, Nat.cast_one, inv_one, one_mul, one_mul] at h
    exact h
  · intro d₁ hd₁ d₂ hd₂
    rw [mem_selbergSupport_iff] at hd₁ hd₂
    have hd₁_ne : d₁ ≠ 0 := (lt_of_lt_of_le Nat.zero_lt_one hd₁.1.1).ne'
    have hd₂_ne : d₂ ≠ 0 := (lt_of_lt_of_le Nat.zero_lt_one hd₂.1.1).ne'
    exact abs_sieveRemainder_Ioc_reciprocal_le_one P M N
      (Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero hd₁_ne hd₂_ne))

/-- Classical Selberg interval sieve bound
`(N : ℝ) / selbergSumG P (reciprocalSieveDensity P) z + z ^ 2` for `1 ≤ z`
(Friedlander–Iwaniec, *Opera de Cribro*, Corollary 7.3). -/
theorem siftedWeightSum_Ioc_le_add_sq (P M N : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    siftedWeightSum (Finset.Ioc M (M + N)) (fun _ ↦ (1 : ℝ)) P ≤
      (N : ℝ) / selbergSumG P (reciprocalSieveDensity P) z + z ^ 2 := by
  have h_card := siftedWeightSum_Ioc_le_card_sq P M N hz
  have h_sub : selbergSupport P z ⊆ Finset.Icc 1 ⌊z⌋₊ :=
    fun d hd ↦ Finset.mem_Icc.mpr (mem_selbergSupport_iff.mp hd).1
  have h_card_nat : (selbergSupport P z).card ≤ ⌊z⌋₊ := by
    calc
      (selbergSupport P z).card ≤ (Finset.Icc 1 ⌊z⌋₊).card := Finset.card_le_card h_sub
      _ = ⌊z⌋₊ + 1 - 1 := Nat.card_Icc 1 ⌊z⌋₊
      _ = ⌊z⌋₊ := Nat.add_sub_cancel ⌊z⌋₊ 1
  have h_card_real : ((selbergSupport P z).card : ℝ) ≤ z :=
    le_trans (by exact_mod_cast h_card_nat) (Nat.floor_le (le_trans zero_le_one hz))
  have h_sq : ((selbergSupport P z).card : ℝ) ^ 2 ≤ z ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h_card_real 2
  linarith

/-! ### 4. Sharpness Counterexamples: Weight Nonnegativity and Parity Phenomenon -/

/-- Sharpness of `∀ n ∈ S, 0 ≤ a n` in `siftedWeightSum_le_weighted_sq_sum`: there exist a finite
set `S = {1, 4}` and real weights `a` with `a 4 < 0` on the composite `4` (`¬ Nat.Prime 4`) such
that at `P = 2` and `z = 1`, for every normalized sieve weight `lam` (`lam 1 = 1`), the squared
Selberg majorant is strictly smaller than `siftedWeightSum S a 2`. -/
theorem exists_neg_weight_siftedWeightSum_gt_sq_majorant :
    ∃ (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ),
      n ∈ S ∧ 1 < n ∧ ¬ n.Prime ∧ a n < 0 ∧
        ∀ lam : ℕ → ℝ, lam 1 = 1 →
          (∑ m ∈ S, a m * (∑ d ∈ (selbergSupport 2 1).filter (fun d ↦ d ∣ m), lam d) ^ 2) <
            siftedWeightSum S a 2 := by
  let S : Finset ℕ := {1, 4}
  let a : ℕ → ℝ := fun m ↦ if m = 4 then -2 else 1
  refine ⟨S, a, 4, by simp [S], by decide, by decide, by norm_num [a], ?_⟩
  intro lam hlam1
  have h_supp : selbergSupport 2 1 = {1} := by
    ext d
    rw [mem_selbergSupport_iff, Finset.mem_singleton]
    have hfloor : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hfloor]
    constructor
    · rintro ⟨⟨hd1, hd_le⟩, _, _⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, one_dvd 2⟩
  have h_sift : siftedWeightSum S a 2 = 1 := by
    rw [sub_siftedWeightSum_eq]
    have hfilt : S.filter (fun m ↦ Nat.Coprime m 2) = {1} := by decide
    rw [hfilt, Finset.sum_singleton]
    norm_num [a]
  have h14 : (1 : ℕ) ≠ 4 := by decide
  have h_maj :
      (∑ m ∈ S, a m * (∑ d ∈ (selbergSupport 2 1).filter (fun d ↦ d ∣ m), lam d) ^ 2) = -1 := by
    rw [h_supp]
    simp only [S, Finset.sum_pair h14]
    have hf1 : ({1} : Finset ℕ).filter (fun d ↦ d ∣ 1) = {1} := by decide
    have hf4 : ({1} : Finset ℕ).filter (fun d ↦ d ∣ 4) = {1} := by decide
    rw [hf1, hf4, Finset.sum_singleton, hlam1]
    norm_num [a]
  rw [h_maj, h_sift]
  norm_num

private lemma sub_sifted_even_card (k : ℕ) :
    ((Finset.Icc 1 (2 * k)).filter (fun n ↦ Nat.Coprime n 2)).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  symm
  refine Finset.card_bij (fun j _ ↦ 2 * j + 1) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.coprime_two_right, Nat.odd_iff]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro j₁ _ j₂ _ h_eq
    omega
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.coprime_two_right, Nat.odd_iff] at hn
    exact ⟨(n - 1) / 2, Finset.mem_range.mpr (by omega), by omega⟩

/-- Concrete parity-phenomenon witness on `[1, 2k]` (`P = 2`, `z = 2`):
1. Every level-distribution remainder at `d ∈ selbergSupport 2 2` vanishes identically (`r_d = 0`),
   and Selberg's $\Lambda^2$ upper bound holds with exact equality
   `siftedWeightSum (Finset.Icc 1 (2 * k)) 1 2 = k = (2 * k) / selbergSumG 2 D 2`.
2. Whenever `8 ≤ k` (`z = 2 < 16 ≤ 2k`), the unsifted set contains the non-prime odd squarefree
   composite `15 = 3 * 5`, forcing the odd prime count in `[1, 2k]` to be strictly smaller than the
   exact quadratic-sieve upper bound `k`. -/
private theorem parity_witness_even_sieve_exact_and_composites (k : ℕ) :
    let S := Finset.Icc 1 (2 * k)
    let D := reciprocalSieveDensity 2
    (∀ d ∈ selbergSupport 2 2,
      sieveRemainder S (fun _ ↦ (1 : ℝ)) (2 * k : ℝ) D.g d = 0) ∧
    siftedWeightSum S (fun _ ↦ (1 : ℝ)) 2 =
      D.g 1 * (2 * k : ℝ) / selbergSumG 2 D 2 ∧
    (8 ≤ k →
      15 ∈ S.filter (fun n ↦ Nat.Coprime n 2) ∧
      Squarefree 15 ∧
      ¬ Nat.Prime 15 ∧
      (((S.filter (fun p ↦ p.Prime ∧ Nat.Coprime p 2)).card : ℝ) <
        siftedWeightSum S (fun _ ↦ (1 : ℝ)) 2)) := by
  intro S D
  have h_supp : selbergSupport 2 2 = {1, 2} := by
    ext d
    rw [mem_selbergSupport_iff, Finset.mem_insert, Finset.mem_singleton]
    have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfloor]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, _⟩
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, by decide⟩, squarefree_one, one_dvd 2⟩
      · exact ⟨⟨by decide, le_rfl⟩, Nat.prime_two.squarefree, dvd_rfl⟩
  have h_ioc : S = Finset.Ioc 0 (0 + 2 * k) := by
    ext n
    simp only [S, Finset.mem_Icc, Finset.mem_Ioc, zero_add]
    omega
  have h_rem : ∀ d ∈ selbergSupport 2 2,
      sieveRemainder S (fun _ ↦ (1 : ℝ)) (2 * k : ℝ) D.g d = 0 := by
    intro d hd
    rw [h_supp, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · rw [sub_sieveRemainder_eq, h_ioc, divisorMultiplesSum_Ioc_const_one 0 (2 * k) le_rfl]
      simp [D]
    · rw [sub_sieveRemainder_eq, h_ioc, divisorMultiplesSum_Ioc_const_one 0 (2 * k) (by decide)]
      simp only [zero_add, Nat.zero_div, tsub_zero, Nat.mul_div_right k Nat.zero_lt_two, D,
        reciprocalSieveDensity_apply]
      ring
  have h_sift_val : siftedWeightSum S (fun _ ↦ (1 : ℝ)) 2 = (k : ℝ) := by
    rw [sub_siftedWeightSum_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, S]
    exact_mod_cast sub_sifted_even_card k
  have h_G2 : selbergSumG 2 D 2 = 2 := by
    rw [sub_selbergSumG_eq, h_supp, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), recipExcess_one]
    have hrec2 : recipExcess D 2 = 1 := by
      rw [sub_recipExcess_eq, Nat.prime_two.primeFactors, Finset.prod_singleton]
      simp only [D, reciprocalSieveDensity_apply]
      norm_num
    rw [hrec2]
    norm_num
  refine ⟨h_rem, ?_, ?_⟩
  · rw [h_sift_val, h_G2]
    simp only [D, reciprocalSieveDensity_apply, Nat.cast_one, inv_one, one_mul]
    ring
  · intro hk8
    have h15_mem : 15 ∈ S.filter (fun n ↦ Nat.Coprime n 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
    have h15_sq : Squarefree 15 := by
      have h35 : (15 : ℕ) = 3 * 5 := by decide
      rw [h35, Nat.squarefree_mul_iff]
      exact ⟨by decide, (by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩
    have h15_not_prime : ¬ Nat.Prime 15 := by decide
    refine ⟨h15_mem, h15_sq, h15_not_prime, ?_⟩
    rw [h_sift_val, ← sub_sifted_even_card k]
    have h_strict :
        S.filter (fun p ↦ p.Prime ∧ Nat.Coprime p 2) ⊂ S.filter (fun n ↦ Nat.Coprime n 2) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun p hp ↦ ?_, fun h_eq ↦ ?_⟩
      · rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.2⟩
      · have h15_in : 15 ∈ S.filter (fun p ↦ p.Prime ∧ Nat.Coprime p 2) := h_eq.symm ▸ h15_mem
        exact h15_not_prime (Finset.mem_filter.mp h15_in).2.1
    exact_mod_cast Finset.card_lt_card h_strict

/-- Congruence-data parity indistinguishability on `[1, 2k]` (`8 ≤ k`): the prime weight
`a_prime` supported on `{3}` (1 prime factor) and the squarefree-composite weight `a_comp`
supported on `{15}` (`15 = 3 * 5`, 2 prime factors) have identical `divisorMultiplesSum` across
all divisors `d ∣ 2`, even though `a_comp` vanishes on all primes. -/
private theorem parity_witness_congruence_indistinguishable {k : ℕ} (hk : 8 ≤ k) :
    let S := Finset.Icc 1 (2 * k)
    let a_prime : ℕ → ℝ := fun n ↦ if n = 3 then 1 else 0
    let a_comp : ℕ → ℝ := fun n ↦ if n = 15 then 1 else 0
    (∀ n ∈ S, 0 ≤ a_prime n ∧ 0 ≤ a_comp n) ∧
    (∑ p ∈ S.filter Nat.Prime, a_prime p) = 1 ∧
    (∑ p ∈ S.filter Nat.Prime, a_comp p) = 0 ∧
    siftedWeightSum S a_comp 2 = 1 ∧
    (∀ d : ℕ, d ∣ 2 → divisorMultiplesSum S a_prime d = divisorMultiplesSum S a_comp d) := by
  intro S a_prime a_comp
  have h3_S : 3 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h15_S : 15 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n _
    constructor
    · dsimp only [a_prime]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · dsimp only [a_comp]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  · have h3_p : 3 ∈ S.filter Nat.Prime := Finset.mem_filter.mpr ⟨h3_S, by decide⟩
    rw [Finset.sum_ite_eq' (S.filter Nat.Prime) 3, ite_eq_left h3_p]
  · have h15_np : 15 ∉ S.filter Nat.Prime :=
      fun h ↦ (by decide : ¬ Nat.Prime 15) (Finset.mem_filter.mp h).2
    rw [Finset.sum_ite_eq' (S.filter Nat.Prime) 15, ite_eq_right h15_np]
  · rw [sub_siftedWeightSum_eq, Finset.sum_ite_eq' (S.filter (fun n ↦ Nat.Coprime n 2)) 15]
    exact ite_eq_left (Finset.mem_filter.mpr ⟨h15_S, by decide⟩)
  · intro d hd2
    rw [sub_divisorMultiplesSum_eq, sub_divisorMultiplesSum_eq]
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with rfl | rfl
    · rw [Finset.sum_ite_eq' (S.filter (fun n ↦ 1 ∣ n)) 3,
        ite_eq_left (Finset.mem_filter.mpr ⟨h3_S, one_dvd 3⟩),
        Finset.sum_ite_eq' (S.filter (fun n ↦ 1 ∣ n)) 15,
        ite_eq_left (Finset.mem_filter.mpr ⟨h15_S, one_dvd 15⟩)]
    · have h3_2 : 3 ∉ S.filter (fun n ↦ 2 ∣ n) :=
        fun h ↦ (by decide : ¬ 2 ∣ 3) (Finset.mem_filter.mp h).2
      have h15_2 : 15 ∉ S.filter (fun n ↦ 2 ∣ n) :=
        fun h ↦ (by decide : ¬ 2 ∣ 15) (Finset.mem_filter.mp h).2
      rw [Finset.sum_ite_eq' (S.filter (fun n ↦ 2 ∣ n)) 3, ite_eq_right h3_2,
        Finset.sum_ite_eq' (S.filter (fun n ↦ 2 ∣ n)) 15, ite_eq_right h15_2]

end PaperLib.NumberTheory.Sieve.ProgressionSieve
