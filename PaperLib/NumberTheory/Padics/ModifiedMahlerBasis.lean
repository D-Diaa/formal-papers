/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Padics.ModifiedMahler
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.Padics.MahlerBasis

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Factorial Digit-Sum Identities and Trinomial Shifted-Carry Bounds

This module proves Legendre digit-sum identities, factorial quotient `p`-adic valuation bounds,
Kummer carry estimates for `PadicInt.shiftedCarryCount`, and the trinomial expansion of products
of binomial polynomials and Mahler basis functions under standard Lean axioms:

1. **Base-`p` digit sums and factorial valuation identities** (`PadicInt.digitSum`,
   `PadicInt.sub_one_mul_factorization_factorial_add_digitSum`,
   `PadicInt.factorization_factorial_eq_modifiedMahlerExp`,
   `PadicInt.factorization_factorial_eq_div_add`,
   `PadicInt.mul_factorization_factorial_div_add_one_le`,
   `PadicInt.factorization_factorial_sub_le`).
2. **Shifted digit-exceedance bounds and trinomial Mahler product expansion**
   (`PadicInt.shiftedCarryCount_add_right_le`,
   `PadicInt.shiftedCarryCount_le_factorization_choose`, `PadicInt.binomialPoly`,
   `PadicInt.trinomialCoeff`, `PadicInt.binomialPoly_mul_eq_sum`, `PadicInt.mahler_mul_eq_sum`,
   `PadicInt.fine_halo_valuation_ineq`).

## Main declarations

* `PadicInt.digitSum`, `PadicInt.sub_one_mul_factorization_factorial_add_digitSum`,
  `PadicInt.factorization_factorial_eq_modifiedMahlerExp`,
  `PadicInt.factorization_factorial_eq_div_add`,
  `PadicInt.mul_factorization_factorial_div_add_one_le`,
  `PadicInt.factorization_factorial_sub_le`.
* `PadicInt.shiftedCarryCount_add_right_le`,
  `PadicInt.shiftedCarryCount_le_factorization_choose`, `PadicInt.binomialPoly`,
  `PadicInt.trinomialCoeff`, `PadicInt.binomialPoly_mul_eq_sum`, `PadicInt.mahler_mul_eq_sum`,
  `PadicInt.fine_halo_valuation_ineq`.
-/

public section

open Filter Polynomial
open scoped BigOperators fwdDiff Nat NNReal Topology

namespace PadicInt

/-! ### 1. Base-`p` digit sums and factorial valuation identities -/

/-- Sum of the base-`p` digits `∑_{i ≤ n} ((n / p^i) % p)` of `n : ℕ`. -/
def digitSum (p n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (n / p ^ i) % p

@[simp]
theorem digitSum_zero (p : ℕ) : digitSum p 0 = 0 := by
  simp [digitSum]

theorem lt_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {i : ℕ} (hi : n < i) :
    n < p ^ i := by
  calc
    n < i := hi
    _ < 2 ^ i := Nat.lt_two_pow_self
    _ ≤ p ^ i := Nat.pow_le_pow_left hp i

private lemma sum_digits_range_eq {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {B : ℕ} (hB : n < B) :
    (∑ i ∈ Finset.range B, (n / p ^ i) % p) = digitSum p n := by
  unfold digitSum
  have hle : n + 1 ≤ B := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  suffices h0 : ∑ i ∈ Finset.Ico (n + 1) B, (n / p ^ i) % p = 0 by omega
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  rw [Nat.div_eq_of_lt (lt_pow_of_two_le hp n (by omega)), Nat.zero_mod]

theorem digitSum_eq_mod_add_digitSum_div {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    digitSum p n = n % p + digitSum p (n / p) := by
  rw [← sum_digits_range_eq hp n (B := n + 2) (by omega), Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one]
  rw [add_comm]
  congr 1
  have hdiv_lt : n / p < n + 1 := by
    have : n / p ≤ n := Nat.div_le_self n p
    omega
  rw [← sum_digits_range_eq hp (n / p) hdiv_lt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]

theorem digitSum_eq_sum_digits {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    digitSum p n = (Nat.digits p n).sum := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [digitSum_eq_mod_add_digitSum_div hp n, Nat.digits_def' hp hn, List.sum_cons,
        ih (n / p) (Nat.div_lt_self hn (by omega))]

theorem one_le_digitSum {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ digitSum p n := by
  rw [digitSum_eq_sum_digits hp]
  have hne : Nat.digits p n ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits p n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero p (by omega)
  have hmem : (Nat.digits p n).getLast hne ∈ Nat.digits p n :=
    List.getLast_mem hne
  have hle : (Nat.digits p n).getLast hne ≤ (Nat.digits p n).sum :=
    List.le_sum_of_mem hmem
  omega

/-- Legendre's digit-sum identity `(p - 1) * (n !).factorization p + digitSum p n = n`. -/
theorem sub_one_mul_factorization_factorial_add_digitSum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * (n !).factorization p + digitSum p n = n := by
  have h1 := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have hmah := sub_one_mul_modifiedMahlerExp_add_digitSum hp.two_le n
  change (p - 1) * modifiedMahlerExp p n + digitSum p n = n at hmah
  have hdig_le : (p.digits n).sum ≤ n := by
    rw [← digitSum_eq_sum_digits hp.two_le]
    conv_rhs => rw [← hmah]
    exact Nat.le_add_left _ _
  rw [digitSum_eq_sum_digits hp.two_le, h1, Nat.sub_add_cancel hdig_le]

/-- Exact equality `(n !).factorization p = modifiedMahlerExp p n` for prime `p`. -/
theorem factorization_factorial_eq_modifiedMahlerExp {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n !).factorization p = modifiedMahlerExp p n := by
  have h1 := sub_one_mul_factorization_factorial_add_digitSum hp n
  have h2 := sub_one_mul_modifiedMahlerExp_add_digitSum hp.two_le n
  change (p - 1) * modifiedMahlerExp p n + digitSum p n = n at h2
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hp1 (by linarith)

/-- Factorial valuation recurrence `v_p(n!) = ⌊n / p⌋ + v_p(⌊n / p⌋!)`. -/
theorem factorization_factorial_eq_div_add {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n !).factorization p = n / p + ((n / p)!).factorization p := by
  have h1 := sub_one_mul_factorization_factorial_add_digitSum hp n
  have h2 := sub_one_mul_factorization_factorial_add_digitSum hp (n / p)
  have hdig := digitSum_eq_mod_add_digitSum_div hp.two_le n
  have hdiv := (Nat.div_add_mod n p).symm
  have hp1_le : 1 ≤ p := hp.one_le
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.eq_of_mul_eq_mul_left hp1
  generalize n / p = q at h2 hdig hdiv ⊢
  generalize n % p = r at hdig hdiv
  zify [hp1_le] at h1 h2 hdig hdiv ⊢
  nlinarith

/-- Lower bound `p * v_p(⌊n / p⌋!) + 1 ≤ v_p(n!)` whenever `p ≤ n`. -/
theorem mul_factorization_factorial_div_add_one_le {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : p ≤ n) :
    p * ((n / p)!).factorization p + 1 ≤ (n !).factorization p := by
  rw [factorization_factorial_eq_div_add hp n]
  have hq_pos : 1 ≤ n / p := Nat.le_div_iff_mul_le hp.pos |>.mpr (by omega)
  have hdig_pos : 1 ≤ digitSum p (n / p) := one_le_digitSum hp.two_le hq_pos
  have hleg := sub_one_mul_factorization_factorial_add_digitSum hp (n / p)
  generalize n / p = q at hq_pos hdig_pos hleg ⊢
  have hp1_le : 1 ≤ p := hp.one_le
  zify [hp1_le] at hleg hdig_pos ⊢
  nlinarith

theorem exists_max_pow_dvd_aux {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    ∃ s q : ℕ, k = p ^ s * q ∧ 1 ≤ q ∧ q % p ≠ 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hmod : k % p = 0
    · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k', rfl⟩
      have hk'_pos : 1 ≤ k' := by
        rcases k' with _ | k'
        · simp at hk
        · omega
      obtain ⟨s, q, hsq, hq1, hqp⟩ := ih k' (by nlinarith) hk'_pos
      exact ⟨s + 1, q, by rw [hsq, pow_succ']; ring, hq1, hqp⟩
    · exact ⟨0, k, by simp, hk, hmod⟩

private lemma digitSum_add_mul_pow {p : ℕ} (hp : 2 ≤ p) (r q k : ℕ) (hr : r < p ^ k) :
    digitSum p (r + q * p ^ k) = (∑ i ∈ Finset.range k, (r / p ^ i) % p) + digitSum p q := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | succ k ih =>
    rw [digitSum_eq_mod_add_digitSum_div hp (r + q * p ^ (k + 1)), Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hmul : r + q * p ^ (k + 1) = r + (q * p ^ k) * p := by rw [pow_succ]; ring
    have hp_pos : 0 < p := by omega
    have hmod : (r + q * p ^ (k + 1)) % p = r % p := by
      rw [hmul, Nat.add_mul_mod_self_right]
    have hdiv : (r + q * p ^ (k + 1)) / p = r / p + q * p ^ k := by
      rw [hmul, Nat.add_mul_div_right _ _ hp_pos]
    have hr_div : r / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp_pos, ← pow_succ]
      exact hr
    rw [hmod, hdiv, ih (r / p) hr_div]
    have hcongr : ∑ i ∈ Finset.range k, ((r / p) / p ^ i) % p =
        ∑ i ∈ Finset.range k, (r / p ^ (i + 1)) % p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hcongr]
    ring

/-- Factorial quotient valuation bound `v_p(m! / n!) ≤ γ + ⌊(m - n - 2) / (p - 1)⌋` for `m - n ≥ 2`,
where `γ = max_{n + 1 ≤ i ≤ m} v_p(i)`. -/
theorem factorization_factorial_sub_le {p : ℕ} (hp : p.Prime) {m n : ℕ} (hmn : n + 2 ≤ m) :
    (m !).factorization p - (n !).factorization p ≤
      ((Finset.Icc (n + 1) m).sup fun i ↦ i.factorization p) + (m - n - 2) / (p - 1) := by
  set γ := (Finset.Icc (n + 1) m).sup fun i ↦ i.factorization p
  have hp2 := hp.two_le
  have hp_pos : 0 < p := hp.pos
  set K := p ^ (γ + 1)
  have hK_pos : 0 < K := pow_pos hp_pos _
  have hdiv_eq : m / K = n / K := by
    apply le_antisymm _ (Nat.div_le_div_right (by omega))
    by_contra hlt
    push Not at hlt
    set t := K * (n / K + 1)
    have ht_gt : n < t := by
      have := Nat.div_add_mod n K
      have := Nat.mod_lt n hK_pos
      dsimp [t]
      nlinarith
    have ht_le : t ≤ m := by
      calc
        t = K * (n / K + 1) := rfl
        _ ≤ K * (m / K) := Nat.mul_le_mul_left K hlt
        _ ≤ m := Nat.mul_div_le m K
    have ht_mem : t ∈ Finset.Icc (n + 1) m := Finset.mem_Icc.mpr ⟨ht_gt, ht_le⟩
    have ht_le_γ : t.factorization p ≤ γ := Finset.le_sup (f := fun i ↦ i.factorization p) ht_mem
    have hdvd : p ^ (γ + 1) ∣ t := ⟨n / K + 1, rfl⟩
    have hge : γ + 1 ≤ t.factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd
    omega
  set q := n / K
  set m' := m % K
  set n' := n % K
  have hm_decomp : m = m' + q * K :=
    (Nat.div_add_mod m K).symm.trans (by rw [hdiv_eq]; dsimp [q, m']; ring)
  have hn_decomp : n = n' + q * K :=
    (Nat.div_add_mod n K).symm.trans (by dsimp [q, n']; ring)
  have hm'_lt : m' < K := Nat.mod_lt m hK_pos
  have hn'_lt : n' < K := Nat.mod_lt n hK_pos
  have hmn_diff : m' - n' = m - n ∧ n' + 2 ≤ m' := by omega
  have hdig_m := digitSum_add_mul_pow hp2 m' q (γ + 1) hm'_lt
  have hdig_n := digitSum_add_mul_pow hp2 n' q (γ + 1) hn'_lt
  rw [← hm_decomp] at hdig_m
  rw [← hn_decomp] at hdig_n
  have hleg_m := sub_one_mul_factorization_factorial_add_digitSum hp m
  have hleg_n := sub_one_mul_factorization_factorial_add_digitSum hp n
  rcases Nat.eq_zero_or_pos γ with hγ0 | hγ_pos
  · have hsum_m : ∑ i ∈ Finset.range (γ + 1), (m' / p ^ i) % p = m' := by
      have hm'_p : m' < p := by dsimp [K] at hm'_lt; rwa [hγ0, zero_add, pow_one] at hm'_lt
      rw [hγ0]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt hm'_p
    have hsum_n : ∑ i ∈ Finset.range (γ + 1), (n' / p ^ i) % p = n' := by
      have hn'_p : n' < p := by dsimp [K] at hn'_lt; rwa [hγ0, zero_add, pow_one] at hn'_lt
      rw [hγ0]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt hn'_p
    rw [hsum_m] at hdig_m
    rw [hsum_n] at hdig_n
    have heq_fac : (p - 1) * (m !).factorization p = (p - 1) * (n !).factorization p := by
      linarith
    have hfac_eq : (m !).factorization p = (n !).factorization p :=
      Nat.eq_of_mul_eq_mul_left (by omega) heq_fac
    simp [hfac_eq]
  · have hnonempty : (Finset.Icc (n + 1) m).Nonempty :=
      Finset.nonempty_Icc.mpr (by omega)
    obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
      Finset.exists_mem_eq_sup (Finset.Icc (n + 1) m) hnonempty (fun i ↦ i.factorization p)
    change γ = i₀.factorization p at hi₀_eq
    rw [Finset.mem_Icc] at hi₀_mem
    have hdvd_i₀ : p ^ γ ∣ i₀ := by
      rw [hi₀_eq]
      exact Nat.ordProj_dvd i₀ p
    have hlt_div_γ : n' / p ^ γ < m' / p ^ γ := by
      rcases hdvd_i₀ with ⟨u, rfl⟩
      have hpg_pos : 0 < p ^ γ := pow_pos hp_pos γ
      have hm_div : m / p ^ γ = m' / p ^ γ + q * p := by
        have hK_eq : q * K = (q * p) * p ^ γ := by dsimp [K]; rw [pow_succ]; ring
        rw [hm_decomp, hK_eq, Nat.add_mul_div_right _ _ hpg_pos]
      have hn_div : n / p ^ γ = n' / p ^ γ + q * p := by
        have hK_eq : q * K = (q * p) * p ^ γ := by dsimp [K]; rw [pow_succ]; ring
        rw [hn_decomp, hK_eq, Nat.add_mul_div_right _ _ hpg_pos]
      have hu_le : u ≤ m / p ^ γ := Nat.le_div_iff_mul_le hpg_pos |>.mpr (by linarith [hi₀_mem.2])
      have hn_lt_u : n / p ^ γ < u := Nat.div_lt_iff_lt_mul hpg_pos |>.mpr (by linarith [hi₀_mem.1])
      linarith
    have hm'_mod_γ : (m' / p ^ γ) % p = m' / p ^ γ :=
      Nat.mod_eq_of_lt (Nat.div_lt_iff_lt_mul (pow_pos hp_pos γ) |>.mpr
        (by simpa [K, pow_succ'] using hm'_lt))
    have hn'_mod_γ : (n' / p ^ γ) % p = n' / p ^ γ :=
      Nat.mod_eq_of_lt (Nat.div_lt_iff_lt_mul (pow_pos hp_pos γ) |>.mpr
        (by simpa [K, pow_succ'] using hn'_lt))
    have hsum_le_max :
        (∑ i ∈ Finset.range γ, (n' / p ^ i) % p) ≤ (p - 1) * γ := by
      have h1 : ∑ i ∈ Finset.range γ, (n' / p ^ i) % p ≤ ∑ _i ∈ Finset.range γ, (p - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := Nat.mod_lt (n' / p ^ i) hp_pos
        omega
      rwa [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at h1
    have hnot_worst :
        ¬ ((∑ i ∈ Finset.range γ, (n' / p ^ i) % p) = (p - 1) * γ ∧
            (∑ i ∈ Finset.range γ, (m' / p ^ i) % p) = 0 ∧
            m' / p ^ γ = n' / p ^ γ + 1) := by
      rintro ⟨hn_max, hm_zero, htop_succ⟩
      have hm'_low_zero : m' % p ^ γ = 0 := by
        by_contra hne
        have hpos_rem : 1 ≤ m' % p ^ γ := Nat.pos_of_ne_zero hne
        have hlt_pg : m' % p ^ γ < p ^ γ := Nat.mod_lt m' (pow_pos hp_pos γ)
        have hd_pos : 1 ≤ digitSum p (m' % p ^ γ) := one_le_digitSum hp2 hpos_rem
        have hd_eq : digitSum p (m' % p ^ γ) = ∑ i ∈ Finset.range γ, (m' / p ^ i) % p := by
          have h0 := digitSum_add_mul_pow hp2 (m' % p ^ γ) 0 γ hlt_pg
          simp only [zero_mul, add_zero, digitSum_zero] at h0
          rw [h0]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hpow_split : p ^ γ = p ^ i * p ^ (γ - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi.le]
          have hm'_rew : m' = m' % p ^ γ + ((m' / p ^ γ) * p ^ (γ - i)) * p ^ i :=
            (Nat.div_add_mod m' (p ^ γ)).symm.trans (by
              generalize m' / p ^ γ = qm
              generalize m' % p ^ γ = rm
              rw [hpow_split]
              ring)
          have hdiv_i : m' / p ^ i = (m' / p ^ γ) * p ^ (γ - i) + (m' % p ^ γ) / p ^ i := by
            conv_lhs => rw [hm'_rew]
            rw [Nat.add_mul_div_right _ _ (pow_pos hp_pos i), add_comm]
          have hp_dvd : p ∣ p ^ (γ - i) := dvd_pow_self p (by omega)
          rcases hp_dvd with ⟨c, hc⟩
          rw [hdiv_i, hc]
          have hmul_p : m' / p ^ γ * (p * c) + m' % p ^ γ / p ^ i =
              m' % p ^ γ / p ^ i + (m' / p ^ γ * c) * p := by ring
          rw [hmul_p, Nat.add_mul_mod_self_right]
        omega
      have hn'_low_max : n' % p ^ γ = p ^ γ - 1 := by
        by_contra hne
        -- At least one digit of `n' % p ^ γ` in `range γ` is `< p - 1`:
        have hex : ∃ i ∈ Finset.range γ, (n' / p ^ i) % p < p - 1 := by
          by_contra hall
          push Not at hall
          have hrec : ∀ t ≤ γ, n' % p ^ t = p ^ t - 1 := by
            intro t ht
            induction t with
            | zero => exact Nat.mod_one n'
            | succ t iht =>
              have hi_ge := hall t (Finset.mem_range.mpr (by omega))
              have hi_lt := Nat.mod_lt (n' / p ^ t) hp_pos
              have hi_eq : (n' / p ^ t) % p = p - 1 := by omega
              have ht_eq := iht (by omega)
              have hmod_step : n' % p ^ (t + 1) = p ^ t * ((n' / p ^ t) % p) + n' % p ^ t := by
                have h1 := (Nat.div_add_mod (n' % (p ^ t * p)) (p ^ t)).symm
                rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ← pow_succ] at h1
                exact h1
              rw [hmod_step, hi_eq, ht_eq]
              have hp1_le : 1 ≤ p := hp.one_le
              have hpt : 1 ≤ p ^ t := Nat.one_le_pow t p hp_pos
              have hpt1 : 1 ≤ p ^ (t + 1) := Nat.one_le_pow (t + 1) p hp_pos
              rw [pow_succ] at hpt1 ⊢
              zify [hp1_le, hpt, hpt1]
              ring
          exact hne (hrec γ le_rfl)
        obtain ⟨i₁, hi₁_mem, hi₁_lt⟩ := hex
        have hstrict : ∑ i ∈ Finset.range γ, (n' / p ^ i) % p < ∑ _i ∈ Finset.range γ, (p - 1) := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₁, hi₁_mem, hi₁_lt⟩
          have := Nat.mod_lt (n' / p ^ i) hp_pos
          omega
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hstrict
        omega
      have hm'_val : m' = p ^ γ * (n' / p ^ γ + 1) := by
        have := (Nat.div_add_mod m' (p ^ γ)).symm
        rw [htop_succ, hm'_low_zero, add_zero] at this
        exact this
      have hn'_val : n' = p ^ γ * (n' / p ^ γ) + (p ^ γ - 1) :=
        (Nat.div_add_mod n' (p ^ γ)).symm.trans (by rw [hn'_low_max])
      have hpg_pos : 1 ≤ p ^ γ := Nat.one_le_pow γ p hp_pos
      have hm'_eq_succ : m' = n' + 1 := by
        generalize n' / p ^ γ = qn at hm'_val hn'_val
        rw [hm'_val, hn'_val]
        zify [hpg_pos]
        ring
      have hmn2 := hmn_diff.2
      omega
    have hdig_ineq :
        (∑ i ∈ Finset.range (γ + 1), (n' / p ^ i) % p) + 2 ≤
          (∑ i ∈ Finset.range (γ + 1), (m' / p ^ i) % p) + (p - 1) * γ := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hm'_mod_γ, hn'_mod_γ]
      generalize (∑ i ∈ Finset.range γ, (n' / p ^ i) % p) = sn at hsum_le_max hnot_worst ⊢
      generalize (∑ i ∈ Finset.range γ, (m' / p ^ i) % p) = sm at hnot_worst ⊢
      generalize m' / p ^ γ = qm at hlt_div_γ hnot_worst ⊢
      generalize n' / p ^ γ = qn at hlt_div_γ hnot_worst ⊢
      generalize (p - 1) * γ = pg at hsum_le_max hnot_worst ⊢
      omega
    have hmul_bound :
        (p - 1) * ((m !).factorization p - (n !).factorization p) ≤
          (p - 1) * γ + (m - n - 2) := by
      have hfn_le : (n !).factorization p ≤ (m !).factorization p :=
        Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero m)
          |>.mpr (Nat.factorial_dvd_factorial (by omega)) p
      rw [Nat.mul_sub_left_distrib]
      have hnm_le : n ≤ m := by omega
      have hmn2 : 2 ≤ m - n := by omega
      zify [Nat.mul_le_mul_left (p - 1) hfn_le, hmn2, hnm_le]
      zify at hleg_m hleg_n hdig_m hdig_n hdig_ineq
      linarith
    have hdiv_le := Nat.div_le_div_right (c := p - 1) hmul_bound
    have hp1_pos : 0 < p - 1 := by omega
    rwa [Nat.mul_div_cancel_left _ hp1_pos,
      Nat.mul_add_div hp1_pos] at hdiv_le

/-! ### 2. Shifted digit-exceedance bounds and trinomial Mahler product expansion -/

/-- Number of base-`p` positions `i ≥ 0` where `(m / p^i) % p < (n / p^(i + 1)) % p`. -/
def shiftedCarryCount (p m n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun i ↦ (m / p ^ i) % p < (n / p ^ (i + 1)) % p)).card

theorem shiftedCarryCount_eq (p m n : ℕ) :
    shiftedCarryCount p m n =
      ((Finset.range (n + 1)).filter (fun i ↦ (m / p ^ i) % p < (n / p ^ (i + 1)) % p)).card := by
  rfl

/-- One-step carry inequality `D(m, n) ≤ D(m + 1, n) + 1` for `p ≥ 2`. -/
theorem shiftedCarryCount_le_succ_add_one {p : ℕ} (hp : 2 ≤ p) (m n : ℕ) :
    shiftedCarryCount p m n ≤ shiftedCarryCount p (m + 1) n + 1 := by
  unfold shiftedCarryCount
  obtain ⟨s, q, hsq, hq1, hqp⟩ := exists_max_pow_dvd_aux hp (m + 1) (by omega)
  set F_m := (Finset.range (n + 1)).filter (fun i ↦ (m / p ^ i) % p < (n / p ^ (i + 1)) % p)
  set F_succ := (Finset.range (n + 1)).filter
    (fun i ↦ ((m + 1) / p ^ i) % p < (n / p ^ (i + 1)) % p)
  have hsub : F_m ⊆ insert s F_succ := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases hi with ⟨hi_range, hi_lt⟩
    rcases lt_trichotomy i s with his | rfl | hsi
    · exfalso
      set r := s - i - 1
      have hs_split : s = (i + 1) + r := by omega
      have hp1 : 1 ≤ p := by omega
      have hps1 : 1 ≤ p ^ r * q := Nat.mul_pos (Nat.one_le_pow r p hp1) hq1
      have hpi1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp1
      have hm_eq : m = p ^ i * (p * (p ^ r * q - 1) + (p - 1)) + (p ^ i - 1) := by
        have h1 : p ^ s * q = p ^ i * p * (p ^ r * q) := by
          rw [hs_split, pow_add, pow_succ]; ring
        zify [hp1, hps1, hpi1] at h1 hsq ⊢
        linarith
      have hrem_lt : p ^ i - 1 < p ^ i := Nat.sub_lt hpi1 zero_lt_one
      have hdiv_i : m / p ^ i = p * (p ^ r * q - 1) + (p - 1) := by
        rw [hm_eq, Nat.mul_add_div hpi1, Nat.div_eq_of_lt hrem_lt, add_zero]
      have hmod_i : (m / p ^ i) % p = p - 1 := by
        have hcomm : p * (p ^ r * q - 1) + (p - 1) = (p - 1) + (p ^ r * q - 1) * p := by ring
        rw [hdiv_i, hcomm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hrhs_lt : (n / p ^ (i + 1)) % p < p := Nat.mod_lt _ (by omega)
      omega
    · exact Finset.mem_insert_self i F_succ
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨hi_range, ?_⟩
      set d := i - s
      have hi_split : i = s + d := by omega
      have hdiv_succ : (m + 1) / p ^ i = q / p ^ d := by
        have hpi_eq : p ^ i = p ^ s * p ^ d := by rw [hi_split, pow_add]
        rw [hsq, hpi_eq, Nat.mul_div_mul_left _ _ (pow_pos (by omega) s)]
      have hq_not_dvd : ¬ (p ^ d ∣ q) := fun hdvd ↦
        hqp (Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self p (by omega)) hdvd))
      have hq_rem_pos : 1 ≤ q % p ^ d :=
        Nat.pos_of_ne_zero fun h0 ↦ hq_not_dvd (Nat.dvd_of_mod_eq_zero h0)
      have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
      have hm_eq : m = p ^ i * (q / p ^ d) + (p ^ s * (q % p ^ d - 1) + (p ^ s - 1)) := by
        have hq_div := (Nat.div_add_mod q (p ^ d)).symm
        have h1 : p ^ s * q = p ^ i * (q / p ^ d) + p ^ s * (q % p ^ d) := by
          calc
            p ^ s * q = p ^ s * (p ^ d * (q / p ^ d) + q % p ^ d) := by rw [← hq_div]
            _ = (p ^ s * p ^ d) * (q / p ^ d) + p ^ s * (q % p ^ d) := by ring
            _ = p ^ i * (q / p ^ d) + p ^ s * (q % p ^ d) := by rw [hi_split, pow_add]
        zify [hq_rem_pos, hps_pos] at h1 hsq ⊢
        linarith
      have htail_lt : p ^ s * (q % p ^ d - 1) + (p ^ s - 1) < p ^ i := by
        have hmod_lt : q % p ^ d < p ^ d := Nat.mod_lt q (pow_pos (by omega) d)
        have hle : q % p ^ d - 1 + 1 ≤ p ^ d := by omega
        calc
          p ^ s * (q % p ^ d - 1) + (p ^ s - 1)
            < p ^ s * (q % p ^ d - 1 + 1) := by zify [hps_pos]; linarith
          _ ≤ p ^ s * p ^ d := Nat.mul_le_mul_left (p ^ s) hle
          _ = p ^ i := by rw [hi_split, pow_add]
      have hdiv_m : m / p ^ i = q / p ^ d := by
        rw [hm_eq, Nat.mul_add_div (pow_pos (by omega) i), Nat.div_eq_of_lt htail_lt, add_zero]
      rwa [hdiv_succ, ← hdiv_m]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le s F_succ)

/-- Monotonicity of `shiftedCarryCount p m n + m` in `m` (`m ≤ ℓ`) for `p ≥ 2`. -/
theorem shiftedCarryCount_add_mono {p m ℓ : ℕ} (hp : 2 ≤ p) (hmℓ : m ≤ ℓ) (n : ℕ) :
    shiftedCarryCount p m n + m ≤ shiftedCarryCount p ℓ n + ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmℓ
  induction d with
  | zero => simp
  | succ d ih =>
    change shiftedCarryCount p m n + m ≤ shiftedCarryCount p (m + d + 1) n + (m + (d + 1))
    have hstep := shiftedCarryCount_le_succ_add_one hp (m + d) n
    omega

/-- `shiftedCarryCount p m n` depends on `n` only through `n / p` (for `p ≥ 2`). -/
theorem shiftedCarryCount_eq_of_div_eq {p m n₁ n₂ : ℕ} (hp : 2 ≤ p) (hdiv : n₁ / p = n₂ / p) :
    shiftedCarryCount p m n₁ = shiftedCarryCount p m n₂ := by
  have hB : ∀ n : ℕ, ∀ B : ℕ, n < B →
      shiftedCarryCount p m n =
        ((Finset.range B).filter (fun i ↦ (m / p ^ i) % p < ((n / p) / p ^ i) % p)).card := by
    intro n B hB
    unfold shiftedCarryCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hrew : n / p ^ (i + 1) = (n / p) / p ^ i := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hrew]
    constructor
    · rintro ⟨hi, hlt⟩
      exact ⟨by omega, hlt⟩
    · rintro ⟨_, hlt⟩
      refine ⟨?_, hlt⟩
      by_contra hge
      have hn_lt : n / p < p ^ i :=
        lt_pow_of_two_le hp (n / p) (by have := Nat.div_le_self n p; omega)
      rw [Nat.div_eq_of_lt hn_lt, Nat.zero_mod] at hlt
      omega
  set B := max n₁ n₂ + 1
  rw [hB n₁ B (by omega), hB n₂ B (by omega), hdiv]

/-- Right-shift inequality `D(m, n + c) ≤ D(m, n) + 1` for `1 ≤ c ≤ p` and `p ≥ 2`. -/
theorem shiftedCarryCount_add_right_le {p m n c : ℕ} (hp : 2 ≤ p) (hc1 : 1 ≤ c) (hc2 : c ≤ p) :
    shiftedCarryCount p m (n + c) ≤ shiftedCarryCount p m n + 1 := by
  have hp_pos : 0 < p := by omega
  have hdiv_le : (n + c) / p ≤ n / p + 1 := by
    have hle : n + c ≤ n + p := by omega
    calc
      (n + c) / p ≤ (n + p) / p := Nat.div_le_div_right hle
      _ = n / p + 1 := Nat.add_div_right n hp_pos
  have hdiv_ge : n / p ≤ (n + c) / p := Nat.div_le_div_right (by omega)
  rcases eq_or_lt_of_le hdiv_ge with heq | hlt
  · rw [shiftedCarryCount_eq_of_div_eq hp heq.symm]
    omega
  · set q := n / p
    have hq_succ : (n + c) / p = q + 1 := le_antisymm hdiv_le hlt
    obtain ⟨s, u, hsu, hu1, hup⟩ := exists_max_pow_dvd_aux hp (q + 1) (Nat.le_add_left 1 q)
    set B := n + c + 1
    have hrew1 : shiftedCarryCount p m (n + c) =
        ((Finset.range B).filter (fun i ↦ (m / p ^ i) % p < ((q + 1) / p ^ i) % p)).card := by
      unfold shiftedCarryCount
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hq_succ]
    have hrew2 : shiftedCarryCount p m n =
        ((Finset.range B).filter (fun i ↦ (m / p ^ i) % p < (q / p ^ i) % p)).card := by
      rw [shiftedCarryCount_eq_of_div_eq hp (rfl : n / p = n / p)]
      unfold shiftedCarryCount
      set F1 := (Finset.range (n + 1)).filter (fun i ↦ (m / p ^ i) % p < (n / p ^ (i + 1)) % p)
      set F2 := (Finset.range B).filter (fun i ↦ (m / p ^ i) % p < (q / p ^ i) % p)
      suffices hF : F1 = F2 from congrArg Finset.card hF
      ext i
      simp only [F1, F2, Finset.mem_filter, Finset.mem_range]
      have hpow : n / p ^ (i + 1) = q / p ^ i := by
        dsimp [q]; rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hpow]
      constructor
      · rintro ⟨hi, h⟩; exact ⟨by dsimp [B]; omega, h⟩
      · rintro ⟨_, h⟩
        refine ⟨?_, h⟩
        by_contra hge
        have hlt_q : q < p ^ i := lt_pow_of_two_le hp q (by have := Nat.div_le_self n p; omega)
        rw [Nat.div_eq_of_lt hlt_q, Nat.zero_mod] at h
        omega
    rw [hrew1, hrew2]
    set F_succ := (Finset.range B).filter (fun i ↦ (m / p ^ i) % p < ((q + 1) / p ^ i) % p)
    set F_q := (Finset.range B).filter (fun i ↦ (m / p ^ i) % p < (q / p ^ i) % p)
    have hsub : F_succ ⊆ insert s F_q := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hi_B, hi_lt⟩
      rcases lt_trichotomy i s with his | rfl | hsi
      · exfalso
        set r := s - i - 1
        have hs_split : s = (i + 1) + r := by omega
        have hdiv_p : (q + 1) / p ^ i = p * (p ^ r * u) := by
          have h1 : p ^ s * u = p ^ i * (p * (p ^ r * u)) := by
            rw [hs_split, pow_add, pow_succ]
            ring
          rw [hsu, h1, Nat.mul_div_cancel_left _ (pow_pos hp_pos i)]
        rw [hdiv_p, Nat.mul_mod_right] at hi_lt
        omega
      · exact Finset.mem_insert_self i F_q
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_filter]
        refine ⟨hi_B, ?_⟩
        set d := i - s
        have hi_split : i = s + d := by omega
        have hdiv_succ : (q + 1) / p ^ i = u / p ^ d := by
          have hpi : p ^ i = p ^ s * p ^ d := by rw [hi_split, pow_add]
          rw [hsu, hpi, Nat.mul_div_mul_left _ _ (pow_pos hp_pos s)]
        have hu_not_dvd : ¬ (p ^ d ∣ u) := fun hdvd ↦
          hup (Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self p (by omega)) hdvd))
        have hu_rem_pos : 1 ≤ u % p ^ d :=
          Nat.pos_of_ne_zero fun h0 ↦ hu_not_dvd (Nat.dvd_of_mod_eq_zero h0)
        have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp_pos
        have hq_eq : q = p ^ i * (u / p ^ d) + (p ^ s * (u % p ^ d - 1) + (p ^ s - 1)) := by
          have hu_div := (Nat.div_add_mod u (p ^ d)).symm
          have h1 : p ^ s * u = p ^ i * (u / p ^ d) + p ^ s * (u % p ^ d) := by
            calc
              p ^ s * u = p ^ s * (p ^ d * (u / p ^ d) + u % p ^ d) := by rw [← hu_div]
              _ = (p ^ s * p ^ d) * (u / p ^ d) + p ^ s * (u % p ^ d) := by ring
              _ = p ^ i * (u / p ^ d) + p ^ s * (u % p ^ d) := by rw [hi_split, pow_add]
          zify [hu_rem_pos, hps_pos] at h1 hsu ⊢
          linarith
        have htail_lt : p ^ s * (u % p ^ d - 1) + (p ^ s - 1) < p ^ i := by
          have hmod_lt : u % p ^ d < p ^ d := Nat.mod_lt u (pow_pos hp_pos d)
          have hle : u % p ^ d - 1 + 1 ≤ p ^ d := by omega
          calc
            p ^ s * (u % p ^ d - 1) + (p ^ s - 1)
              < p ^ s * (u % p ^ d - 1 + 1) := by zify [hps_pos]; linarith
            _ ≤ p ^ s * p ^ d := Nat.mul_le_mul_left (p ^ s) hle
            _ = p ^ i := by rw [hi_split, pow_add]
        have hdiv_q : q / p ^ i = u / p ^ d := by
          rw [hq_eq, Nat.mul_add_div (pow_pos hp_pos i), Nat.div_eq_of_lt htail_lt, add_zero]
        rwa [hdiv_q, ← hdiv_succ]
    calc
      F_succ.card ≤ (insert s F_q).card := Finset.card_le_card hsub
      _ ≤ F_q.card + 1 := Finset.card_insert_le s F_q

theorem shiftedCarryCount_add_mul_prime_le {p m n ℓ : ℕ} (hp : 2 ≤ p) :
    shiftedCarryCount p m (n + p * ℓ) ≤ shiftedCarryCount p m n + ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hstep := shiftedCarryCount_add_right_le hp (m := m) (n := n + p * ℓ) (c := p)
      (by omega) le_rfl
    have heq : n + p * (ℓ + 1) = n + p * ℓ + p := by ring
    rw [heq]
    omega

/-- Kummer bound `D(m, n) ≤ v_p(m.choose (m - n / p))` whenever `n / p ≤ m`. -/
theorem shiftedCarryCount_le_factorization_choose {p : ℕ} (hp : p.Prime) {m n : ℕ}
    (hmn : n / p ≤ m) :
    shiftedCarryCount p m n ≤ (m.choose (m - n / p)).factorization p := by
  set q := n / p
  have hqm : q ≤ m := hmn
  set k := m - q
  have hkm : k ≤ m := Nat.sub_le m q
  have hmk : m - k = q := Nat.sub_sub_self hqm
  set b := max (Nat.log p m + 1) (n + 2)
  have hlog : Nat.log p m < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  rw [Nat.factorization_choose hp hkm hlog, hmk]
  unfold shiftedCarryCount
  set S := (Finset.range (n + 1)).filter (fun i ↦ (m / p ^ i) % p < (n / p ^ (i + 1)) % p)
  set T := (Finset.Ico 1 b).filter (fun j ↦ p ^ j ≤ k % p ^ j + q % p ^ j)
  have hinj : ∀ i ∈ S, i + 1 ∈ T := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hib : i + 1 < b := lt_of_lt_of_le (by omega : i + 1 < n + 2) (le_max_right _ _)
    refine ⟨⟨by omega, hib⟩, ?_⟩
    by_contra hlt
    push Not at hlt
    have hm_eq : k + q = m := Nat.sub_add_cancel hqm
    have hno_carry : m % p ^ (i + 1) = k % p ^ (i + 1) + q % p ^ (i + 1) := by
      rw [← hm_eq, Nat.add_mod, Nat.mod_eq_of_lt hlt]
    have hge_mod : q % p ^ (i + 1) ≤ m % p ^ (i + 1) := by
      rw [hno_carry]; exact Nat.le_add_left _ _
    have hdiv_ge : q % p ^ (i + 1) / p ^ i ≤ m % p ^ (i + 1) / p ^ i :=
      Nat.div_le_div_right hge_mod
    have hdigit : ∀ x : ℕ, x % p ^ (i + 1) / p ^ i = (x / p ^ i) % p := fun x ↦ by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [hdigit, hdigit] at hdiv_ge
    have hnp : n / p ^ (i + 1) = q / p ^ i := by
      dsimp [q]; rw [pow_succ', Nat.div_div_eq_div_mul]
    have hi2 := hi.2
    rw [hnp] at hi2
    linarith
  calc
    S.card = (S.image (· + 1)).card :=
      (Finset.card_image_of_injective S (add_left_injective 1)).symm
    _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr hinj)

/-- Falling-factorial binomial polynomial `(m !)⁻¹ * X(X - 1)⋯(X - m + 1) ∈ ℚ[X]`. -/
noncomputable def binomialPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 => binomialPoly m * (X - C (m : ℚ)) * C (((m + 1 : ℕ) : ℚ)⁻¹)

@[simp]
theorem binomialPoly_eval_natCast (m k : ℕ) :
    (binomialPoly m).eval (k : ℚ) = (k.choose m : ℚ) := by
  induction m with
  | zero => simp [binomialPoly]
  | succ m ih =>
    rw [binomialPoly, eval_mul, eval_mul, ih, eval_sub, eval_X, eval_C, eval_C]
    have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hkm : k < m
    · rw [Nat.choose_eq_zero_of_lt hkm, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · push Not at hkm
      have hrec := Nat.choose_succ_right_eq k m
      have hcast : ((k.choose (m + 1) * (m + 1) : ℕ) : ℚ) =
          ((k.choose m * (k - m) : ℕ) : ℚ) := by exact_mod_cast hrec
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkm] at hcast
      exact ((eq_mul_inv_iff_mul_eq₀ hm1_ne).mpr hcast).symm

/-- Generalized trinomial coefficient `j ! / ((j - m)! (j - n)! (m + n - j)!)`, expressed
division-freely as `j.choose m * m.choose (j - n)`. -/
def trinomialCoeff (j m n : ℕ) : ℕ :=
  j.choose m * m.choose (j - n)

theorem trinomialCoeff_eq (j m n : ℕ) :
    trinomialCoeff j m n = j.choose m * m.choose (j - n) := by
  rfl

theorem trinomialCoeff_mul_factorials {j m n : ℕ} (hm : m ≤ j) (hn : n ≤ j) (hmn : j ≤ m + n) :
    trinomialCoeff j m n * (j - m)! * (j - n)! * (m + n - j)! = j ! := by
  unfold trinomialCoeff
  have h1 := Nat.choose_mul_factorial_mul_factorial hm
  have hjn_le : j - n ≤ m := by omega
  have hsub : m - (j - n) = m + n - j := by omega
  have h2 := Nat.choose_mul_factorial_mul_factorial hjn_le
  rw [hsub] at h2
  calc
    j.choose m * m.choose (j - n) * (j - m)! * (j - n)! * (m + n - j)!
      = j.choose m * (m.choose (j - n) * (j - n)! * (m + n - j)!) * (j - m)! := by ring
    _ = j.choose m * m ! * (j - m)! := by rw [h2]
    _ = j ! := h1

theorem nat_choose_mul_choose_eq_sum (k m n : ℕ) :
    k.choose m * k.choose n =
      ∑ j ∈ Finset.Icc (max m n) (m + n), trinomialCoeff j m n * k.choose j := by
  by_cases hkm : k < m
  · rw [Nat.choose_eq_zero_of_lt hkm, zero_mul]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  · push Not at hkm
    have hk_eq : m + (k - m) = k := Nat.add_sub_of_le hkm
    have hv2 : k.choose n = ∑ i ∈ Finset.range (n + 1), m.choose i * (k - m).choose (n - i) := by
      conv_lhs => rw [← hk_eq]
      rw [Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ m.choose a * (k - m).choose b)]
    rw [hv2, Finset.mul_sum]
    have hstep : ∀ i ≤ n,
        k.choose m * (m.choose i * (k - m).choose (n - i)) =
          if i ≤ m then trinomialCoeff (m + n - i) m n * k.choose (m + n - i) else 0 := by
      intro i hi
      split_ifs with him
      · set j := m + n - i
        have hjm : m ≤ j := by omega
        have hjn : j - n = m - i := by omega
        have hj_sub_m : j - m = n - i := by omega
        have hcm : k.choose m * (k - m).choose (j - m) = k.choose j * j.choose m :=
          (Nat.choose_mul hjm).symm
        rw [← hj_sub_m]
        calc
          k.choose m * (m.choose i * (k - m).choose (j - m))
            = (k.choose m * (k - m).choose (j - m)) * m.choose (m - i) := by
              rw [Nat.choose_symm him]; ring
          _ = (k.choose j * j.choose m) * m.choose (j - n) := by rw [hcm, hjn]
          _ = trinomialCoeff j m n * k.choose j := by unfold trinomialCoeff; ring
      · rw [Nat.choose_eq_zero_of_lt (show m < i by omega), zero_mul, mul_zero]
    calc
      ∑ i ∈ Finset.range (n + 1), k.choose m * (m.choose i * (k - m).choose (n - i))
        = ∑ i ∈ Finset.range (n + 1),
            if i ≤ m then trinomialCoeff (m + n - i) m n * k.choose (m + n - i) else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ hstep i (by rw [Finset.mem_range] at hi; omega)
      _ = ∑ i ∈ Finset.Icc 0 (min m n),
            trinomialCoeff (m + n - i) m n * k.choose (m + n - i) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and,
            le_min_iff]
          omega
      _ = ∑ j ∈ Finset.Icc (max m n) (m + n), trinomialCoeff j m n * k.choose j := by
          refine Finset.sum_bij (fun i _ ↦ m + n - i) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi ⊢
            omega
          · intro i₁ hi₁ i₂ hi₂ heq
            rw [Finset.mem_Icc] at hi₁ hi₂
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            exact ⟨m + n - j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
          · intro _ _; rfl

/-- Polynomial product identity `\binom{X}{m} \binom{X}{n} = ∑_j trinomialCoeff j m n \binom{X}{j}`
in `ℚ[X]`. -/
theorem binomialPoly_mul_eq_sum (m n : ℕ) :
    binomialPoly m * binomialPoly n =
      ∑ j ∈ Finset.Icc (max m n) (m + n), C (trinomialCoeff j m n : ℚ) * binomialPoly j := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (evalRingHom (k : ℚ)) (binomialPoly m * binomialPoly n) =
    (evalRingHom (k : ℚ))
      (∑ j ∈ Finset.Icc (max m n) (m + n), C (trinomialCoeff j m n : ℚ) * binomialPoly j)
  simp only [map_mul, map_sum, coe_evalRingHom, eval_C, binomialPoly_eval_natCast]
  exact_mod_cast nat_choose_mul_choose_eq_sum k m n

/-- Continuous Mahler basis product expansion in `C(ℤ_[p], ℤ_[p])`. -/
theorem mahler_mul_eq_sum (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    (mahler m : C(ℤ_[p], ℤ_[p])) * mahler n =
      ∑ j ∈ Finset.Icc (max m n) (m + n), trinomialCoeff j m n • (mahler j : C(ℤ_[p], ℤ_[p])) := by
  set lhs : C(ℤ_[p], ℤ_[p]) := (mahler m : C(ℤ_[p], ℤ_[p])) * mahler n
  set rhs : C(ℤ_[p], ℤ_[p]) :=
    ∑ j ∈ Finset.Icc (max m n) (m + n), trinomialCoeff j m n • (mahler j : C(ℤ_[p], ℤ_[p]))
  refine ContinuousMap.coe_injective (PadicInt.denseRange_natCast.equalizer
    (map_continuous lhs) (map_continuous rhs) (funext fun k ↦ ?_))
  dsimp only [Function.comp_apply, lhs, rhs]
  simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    nsmul_eq_mul, ContinuousMap.natCast_apply, mahler_natCast_eq]
  exact_mod_cast nat_choose_mul_choose_eq_sum k m n

/-- Fine trinomial halo valuation inequality: whenever `max s t ≤ m ≤ s + t`,
`D(m, n) ≤ s - m + ⌊n / p⌋ + max(t + v_p(t!) - v_p(n!), 0) + v_p(trinomialCoeff m s t)`. -/
theorem fine_halo_valuation_ineq {p : ℕ} (hp : p.Prime) {m n s t : ℕ}
    (hmax : max s t ≤ m) (hsum : m ≤ s + t) :
    (shiftedCarryCount p m n : ℤ) ≤
      (s : ℤ) - (m : ℤ) + (n / p : ℤ) +
        max ((t : ℤ) + ((t !).factorization p : ℤ) - ((n !).factorization p : ℤ)) 0 +
        ((trinomialCoeff m s t).factorization p : ℤ) := by
  have hsm : s ≤ m := le_of_max_le_left hmax
  have htm : t ≤ m := le_of_max_le_right hmax
  -- Auxiliary Case (a): when `n / p ≤ t`
  have hcase_a : ∀ n' : ℕ, n' / p ≤ t →
      (shiftedCarryCount p m n' : ℤ) ≤
        ((s + t - m : ℕ) : ℤ) + ((t !).factorization p : ℤ) -
          (((n' / p)!).factorization p : ℤ) + ((trinomialCoeff m s t).factorization p : ℤ) := by
    intro n' hqn
    set q := n' / p
    have hqm : q ≤ m := hqn.trans htm
    have hmt_le : m - t ≤ m - q := by omega
    obtain ⟨R, hR⟩ := Nat.factorial_dvd_factorial hmt_le
    have hR_ne : R ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hR; exact Nat.factorial_ne_zero _ hR
    have hms_le_t : m - s ≤ t := by omega
    have hcomb : t ! * trinomialCoeff m s t * (m - t)! =
        m.choose (m - q) * q ! * (m - q)! * t.choose (m - s) := by
      have htri := trinomialCoeff_mul_factorials hsm htm hsum
      have hct := Nat.choose_mul_factorial_mul_factorial hms_le_t
      have hsub_ts : t - (m - s) = s + t - m := by omega
      rw [hsub_ts] at hct
      have hcm := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le m q)
      have hsub_mq : m - (m - q) = q := Nat.sub_sub_self hqm
      rw [hsub_mq] at hcm
      have hden_pos : 0 < (m - s)! * (s + t - m)! :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hden_pos
      calc
        t ! * trinomialCoeff m s t * (m - t)! * ((m - s)! * (s + t - m)!)
          = t ! * (trinomialCoeff m s t * (m - s)! * (m - t)! * (s + t - m)!) := by ring
        _ = t ! * m ! := by rw [htri]
        _ = m ! * (t.choose (m - s) * (m - s)! * (s + t - m)!) := by rw [hct]; ring
        _ = (m.choose (m - q) * (m - q)! * q !) * t.choose (m - s) *
              ((m - s)! * (s + t - m)!) := by rw [hcm]; ring
        _ = m.choose (m - q) * q ! * (m - q)! * t.choose (m - s) *
              ((m - s)! * (s + t - m)!) := by ring
    rw [hR] at hcomb
    have hcancel : t ! * trinomialCoeff m s t =
        (m.choose (m - q) * q !) * (R * t.choose (m - s)) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - t))
      calc
        t ! * trinomialCoeff m s t * (m - t)!
          = m.choose (m - q) * q ! * ((m - t)! * R) * t.choose (m - s) := hcomb
        _ = (m.choose (m - q) * q !) * (R * t.choose (m - s)) * (m - t)! := by ring
    have htri_pos : 0 < trinomialCoeff m s t := by
      unfold trinomialCoeff
      exact Nat.mul_pos (Nat.choose_pos hsm) (Nat.choose_pos (by omega))
    have hfac_ge :
        (m.choose (m - q)).factorization p + (q !).factorization p ≤
          (t !).factorization p + (trinomialCoeff m s t).factorization p := by
      have hdvd : m.choose (m - q) * q ! ∣ t ! * trinomialCoeff m s t :=
        ⟨R * t.choose (m - s), hcancel⟩
      have hle := (Nat.factorization_le_iff_dvd
        (mul_ne_zero (Nat.choose_pos (Nat.sub_le m q)).ne' (Nat.factorial_ne_zero q))
        (mul_ne_zero (Nat.factorial_ne_zero t) htri_pos.ne')).mpr hdvd p
      rwa [Nat.factorization_mul (Nat.choose_pos (Nat.sub_le m q)).ne' (Nat.factorial_ne_zero q),
        Nat.factorization_mul (Nat.factorial_ne_zero t) htri_pos.ne',
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply] at hle
    have hkummer := shiftedCarryCount_le_factorization_choose hp hqm
    zify at hkummer hfac_ge ⊢
    linarith
  by_cases hqt : n / p ≤ t
  · have ha := hcase_a n hqt
    have hfn := factorization_factorial_eq_div_add hp n
    have hexp_ge :
        (t : ℤ) + ((t !).factorization p : ℤ) - ((n !).factorization p : ℤ) ≤
          max ((t : ℤ) + ((t !).factorization p : ℤ) - ((n !).factorization p : ℤ)) 0 :=
      le_max_left _ _
    have hstm : ((s + t - m : ℕ) : ℤ) = (s : ℤ) + (t : ℤ) - (m : ℤ) := by omega
    rw [hstm] at ha
    zify at hfn
    linarith
  · push Not at hqt
    set ℓ := n / p - t
    set n' := p * t + n % p
    have hn'_div : n' / p = t := by
      dsimp [n']
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Nat.mod_lt n hp.pos), add_zero]
    have hn_eq : n = n' + p * ℓ := by
      have := (Nat.div_add_mod n p).symm
      dsimp [n', ℓ]
      have hsub : t + (n / p - t) = n / p := by omega
      calc
        n = p * (n / p) + n % p := this
        _ = p * (t + (n / p - t)) + n % p := by rw [hsub]
        _ = p * t + n % p + p * (n / p - t) := by ring
    have ha := hcase_a n' (by rw [hn'_div])
    rw [hn'_div] at ha
    have hshift : shiftedCarryCount p m n ≤ shiftedCarryCount p m n' + ℓ := by
      rw [hn_eq]
      exact shiftedCarryCount_add_mul_prime_le hp.two_le
    have hmax0 : (0 : ℤ) ≤
        max ((t : ℤ) + ((t !).factorization p : ℤ) - ((n !).factorization p : ℤ)) 0 :=
      le_max_right _ _
    have hstm : ((s + t - m : ℕ) : ℤ) = (s : ℤ) + (t : ℤ) - (m : ℤ) := by omega
    rw [hstm] at ha
    have hℓ : (ℓ : ℤ) = (n / p : ℤ) - (t : ℤ) := by dsimp [ℓ]; omega
    zify at hshift
    linarith

end PadicInt
