/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.NNReal.Basic
public import PaperLib.Data.Nat.KummerResidues

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Radix Carry, Kummer Digit Dominance, Binomial Valuations, and `ℝ≥0` Weights

This module bridges `PaperLib.Data.Nat.RadixCarry`, `PaperLib.Data.Nat.KummerResidues`,
Lucas's binomial theorem, partial-order structures on `ℕ`, and `ℝ≥0` valuation norms and residue
density weights. All results are proved in Lean 4 from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) without external axioms.

## Main definitions

* `PaperLib.Data.NNReal.radixCarryAt`: per-digit carry indicator `0` or `1` in base `b` addition.
* `PaperLib.Data.NNReal.instDecidableIsDigitDominating`: computable scoped decidability instance
  for `Nat.IsDigitDominating`.
* `PaperLib.Data.NNReal.digitDominatingPartialOrder`: non-instance bundled `PartialOrder ℕ`
  induced by base-`b` digit dominance (`2 ≤ b`).
* `PaperLib.Data.NNReal.pAdicBinomialNorm`: nonnegative real `p`-adic binomial valuation norm
  `(p : ℝ≥0)⁻¹ ^ (n.choose k).factorization p`.
* `PaperLib.Data.NNReal.radixCarryDensityWeight`: `ℝ≥0` density of `T`-digit base-`b`
  dominating residues for `k`.
* `PaperLib.Data.NNReal.crtDigitDomDensity`: `ℝ≥0` Chinese Remainder density across primes `S`.

## Main results

* `PaperLib.Data.NNReal.radixCarry_eq_sum_radixCarryAt`: total carry equals the sum of
  `radixCarryAt` over `Finset.range T` for `Nat.log b (m + n) ≤ T`.
* `PaperLib.Data.NNReal.kummerPrimeValuation_choose_eq_carrySum` and
  `PaperLib.Data.NNReal.padicValNat_choose_eq_carrySum`: Kummer's theorem in per-digit carry-sum
  form.
* `PaperLib.Data.NNReal.kummerLucas_choose_modEq_prod_digits` and
  `PaperLib.Data.NNReal.prime_dvd_choose_iff_exists_digit_choose_zero`: Lucas's congruence and
  digitwise prime-divisibility criterion.
* `PaperLib.Data.NNReal.glaisher_card_not_dvd_choose` and
  `PaperLib.Data.NNReal.glaisher_card_not_dvd_choose_Iic`: Glaisher's residue count formula.
* `PaperLib.Data.NNReal.prod_pAdicBinomialNorm_eq_inv_choose`: adelic product formula in `ℝ≥0`.
* `PaperLib.Data.NNReal.crtDigitDomDensity_eq_prod` and
  `PaperLib.Data.NNReal.crtDigitDomDensity_interval_sandwich`: CRT multiplicativity and interval
  density sandwich in `ℝ≥0`.

## References

* E. E. Kummer, *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*,
  J. Reine Angew. Math. **44** (1852), 93–146, doi:10.1515/crll.1852.44.93.
* É. Lucas, *Théorie des fonctions numériques simplement périodiques*,
  Amer. J. Math. **1** (1878), 184–196, doi:10.2307/2369308.
* N. J. Fine, *Binomial coefficients modulo a prime*,
  Amer. Math. Monthly **54** (1947), 589–592, doi:10.2307/2304500.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed.,
  Addison-Wesley, 1994, ISBN 978-0-201-55802-9.
-/

public section

open scoped NNReal

namespace PaperLib.Data.NNReal

open Finset

/-! ## Digit Dominance, Carry-Free Addition, and Per-Digit Carry Indicators -/

/-- Per-digit carry indicator `radixCarryAt b m n i`: equals `1` if `2 ≤ b` and adding `m` and
`n` in base `b` produces a carry across position `i`, and `0` otherwise. -/
def radixCarryAt (b m n i : ℕ) : ℕ :=
  if 2 ≤ b ∧ b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1) then 1 else 0

/-- Evaluation equation for `radixCarryAt`. -/
@[grind =]
theorem radixCarryAt_apply (b m n i : ℕ) :
    radixCarryAt b m n i =
      if 2 ≤ b ∧ b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1) then 1 else 0 := by
  unfold radixCarryAt; rfl

/-- Characterization of when `radixCarryAt b m n i` equals `1`. -/
@[grind =]
theorem radixCarryAt_eq_one_iff {b m n i : ℕ} :
    radixCarryAt b m n i = 1 ↔ 2 ≤ b ∧ b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1) := by
  rw [radixCarryAt_apply]; split_ifs <;> simp_all

/-- Characterization of when `radixCarryAt b m n i` equals `0`. -/
@[grind =]
theorem radixCarryAt_eq_zero_iff {b m n i : ℕ} :
    radixCarryAt b m n i = 0 ↔ b < 2 ∨ m % b ^ (i + 1) + n % b ^ (i + 1) < b ^ (i + 1) := by
  rw [radixCarryAt_apply]
  split_ifs with h
  · constructor
    · intro h0; exact False.elim h0
    · rintro (hb | hlt)
      · exact absurd h.1 (not_le_of_gt hb)
      · exact absurd h.2 (not_le_of_gt hlt)
  · constructor
    · intro _; by_cases hb : 2 ≤ b
      · right; exact lt_of_not_ge fun hle ↦ h ⟨hb, hle⟩
      · left; exact lt_of_not_ge hb
    · intro _; rfl

@[simp, grind =]
theorem radixCarryAt_of_lt_two {b : ℕ} (hb : b < 2) (m n i : ℕ) :
    radixCarryAt b m n i = 0 :=
  radixCarryAt_eq_zero_iff.mpr (Or.inl hb)

@[simp, grind =]
theorem radixCarryAt_zero_left (b n i : ℕ) : radixCarryAt b 0 n i = 0 := by
  rw [radixCarryAt_eq_zero_iff]
  by_cases hb : 2 ≤ b
  · right; simpa only [Nat.zero_mod, zero_add] using Nat.mod_lt n (pow_pos (by omega) _)
  · left; omega

@[simp, grind =]
theorem radixCarryAt_zero_right (b m i : ℕ) : radixCarryAt b m 0 i = 0 := by
  rw [radixCarryAt_eq_zero_iff]
  by_cases hb : 2 ≤ b
  · right; simpa only [Nat.zero_mod, add_zero] using Nat.mod_lt m (pow_pos (by omega) _)
  · left; omega

theorem radixCarryAt_comm (b m n i : ℕ) : radixCarryAt b m n i = radixCarryAt b n m i := by
  simp only [radixCarryAt_apply, add_comm]

theorem radixCarryAt_le_one (b m n i : ℕ) : radixCarryAt b m n i ≤ 1 := by
  rw [radixCarryAt_apply]; split_ifs <;> omega

@[simp, grind =]
theorem radixCarryAt_eq_zero_of_add_lt {b m n i : ℕ} (h : m + n < b ^ (i + 1)) :
    radixCarryAt b m n i = 0 := by
  rw [radixCarryAt_eq_zero_iff]; right
  have hm := Nat.mod_le m (b ^ (i + 1))
  have hn := Nat.mod_le n (b ^ (i + 1))
  omega

/-- Equivalent characterization of digit dominance via vanishing of `Nat.radixCarry`. -/
theorem isDigitDominating_iff_radixCarry_zero {b k m : ℕ} (hb : 2 ≤ b) (hkm : k ≤ m) :
    Nat.IsDigitDominating b k m ↔ Nat.radixCarry b k (m - k) = 0 := by
  rw [← Nat.isCarryFree_sub_iff_isDigitDominating hb hkm, Nat.isCarryFree_iff]
  exact and_iff_right hb

/-- Characterization of zero subtraction carry via digitwise dominance (`b ≥ 2`, `k ≤ m`). -/
theorem radixCarry_sub_eq_zero_iff {b k m : ℕ} (hb : 2 ≤ b) (hkm : k ≤ m) :
    Nat.radixCarry b k (m - k) = 0 ↔ ∀ i : ℕ, k / b ^ i % b ≤ m / b ^ i % b := by
  rw [← isDigitDominating_iff_radixCarry_zero hb hkm, Nat.isDigitDominating_iff]

theorem isDigitDominating_iff_le_and_radixCarry_zero {b k m : ℕ} (hb : 2 ≤ b) :
    Nat.IsDigitDominating b k m ↔ k ≤ m ∧ Nat.radixCarry b k (m - k) = 0 := by
  constructor
  · intro h
    have hkm : k ≤ m := h.le hb
    exact ⟨hkm, (isDigitDominating_iff_radixCarry_zero hb hkm).mp h⟩
  · rintro ⟨hkm, hrc⟩
    exact (isDigitDominating_iff_radixCarry_zero hb hkm).mpr hrc

theorem isDigitDominating_radixCarry_tfae {b k m : ℕ} (hb : 2 ≤ b) (hkm : k ≤ m) :
    List.TFAE
      [ Nat.IsDigitDominating b k m
      , Nat.IsCarryFree b k (m - k)
      , Nat.radixCarry b k (m - k) = 0
      , (Nat.digits b m).sum = (Nat.digits b k).sum + (Nat.digits b (m - k)).sum
      , ∀ i : ℕ, k / b ^ i % b + (m - k) / b ^ i % b < b
      , ∀ i : ℕ, k / b ^ i % b ≤ m / b ^ i % b ] := by
  have hcf := Nat.isCarryFree_tfae hb (m := k) (n := m - k)
  rw [Nat.add_sub_cancel' hkm] at hcf
  tfae_have 1 ↔ 2 := (Nat.isCarryFree_sub_iff_isDigitDominating hb hkm).symm
  tfae_have 2 ↔ 3 := by rw [Nat.isCarryFree_iff]; exact and_iff_right hb
  tfae_have 2 ↔ 4 := hcf.out 1 2
  tfae_have 2 ↔ 5 := hcf.out 1 3
  tfae_have 1 ↔ 6 := Nat.isDigitDominating_iff
  tfae_finish

/-- Per-digit carry indicator equals `(m + n) / b^(i+1) - (m / b^(i+1) + n / b^(i+1))`. -/
theorem radixCarryAt_eq_div_sub {b : ℕ} (hb : 2 ≤ b) (m n i : ℕ) :
    radixCarryAt b m n i =
      (m + n) / b ^ (i + 1) - (m / b ^ (i + 1) + n / b ^ (i + 1)) := by
  have hpow : 0 < b ^ (i + 1) := pow_pos (by omega) _
  rw [radixCarryAt_apply]
  split_ifs with h
  · rw [Nat.add_div_eq_of_le_mod_add_mod h.2 hpow]
    omega
  · have hlt : m % b ^ (i + 1) + n % b ^ (i + 1) < b ^ (i + 1) :=
      lt_of_not_ge fun hge ↦ h ⟨hb, hge⟩
    rw [Nat.add_div_eq_of_add_mod_lt hlt]
    omega

theorem add_div_pow_succ_eq_add_radixCarryAt {b : ℕ} (hb : 2 ≤ b) (m n i : ℕ) :
    (m + n) / b ^ (i + 1) = m / b ^ (i + 1) + n / b ^ (i + 1) + radixCarryAt b m n i := by
  have hle : m / b ^ (i + 1) + n / b ^ (i + 1) ≤ (m + n) / b ^ (i + 1) :=
    Nat.div_add_div_le_add_div
  rw [radixCarryAt_eq_div_sub hb]
  omega

/-- `Nat.radixCarry b m n` equals the sum of `radixCarryAt b m n i` over `Finset.range T`
whenever `Nat.log b (m + n) ≤ T`. -/
theorem radixCarry_eq_sum_radixCarryAt {b m n T : ℕ} (hb : 2 ≤ b)
    (hT : Nat.log b (m + n) ≤ T) :
    Nat.radixCarry b m n = ∑ i ∈ Finset.range T, radixCarryAt b m n i := by
  rw [Nat.radixCarry_eq_card_Ico hb (Nat.lt_succ_of_le hT)]
  have hsum :
      ∑ i ∈ Finset.range T, radixCarryAt b m n i =
        #{i ∈ Finset.range T | b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1)} := by
    have hboole :
        (∑ i ∈ Finset.range T,
          if b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1) then (1 : ℕ) else 0) =
          #{i ∈ Finset.range T | b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1)} := by
      simpa only [Nat.cast_id] using
        (Finset.natCast_card_filter (R := ℕ)
          (fun i ↦ b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1)) (Finset.range T)).symm
    rw [← hboole]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [radixCarryAt_apply, hb]
  rw [hsum]
  refine (Finset.card_bij (fun i _ ↦ i + 1) ?_ ?_ ?_).symm
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, hic⟩
    have hi_lt : i < T := Finset.mem_range.mp hir
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hic⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hji, hjc⟩
    rcases Finset.mem_Ico.mp hji with ⟨hj1, hjT⟩
    refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [hj_eq]
    exact hjc

theorem radixCarry_eq_sum_radixCarryAt_of_lt {b m n T : ℕ} (hb : 2 ≤ b)
    (hT : m + n < b ^ T) :
    Nat.radixCarry b m n = ∑ i ∈ Finset.range T, radixCarryAt b m n i := by
  apply radixCarry_eq_sum_radixCarryAt hb
  by_cases h0 : m + n = 0
  · simp [h0]
  · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by omega : 1 < b) h0).mpr hT)

theorem sum_div_pow_succ_add_eq_sum_radixCarryAt {b m n T : ℕ} (hb : 2 ≤ b)
    (hT : m + n < b ^ T) :
    ∑ i ∈ Finset.range T, (m + n) / b ^ (i + 1) =
      ∑ i ∈ Finset.range T, m / b ^ (i + 1) +
        ∑ i ∈ Finset.range T, n / b ^ (i + 1) +
        ∑ i ∈ Finset.range T, radixCarryAt b m n i := by
  rw [← radixCarry_eq_sum_radixCarryAt_of_lt hb hT]
  exact Nat.sum_div_pow_succ_add hb hT

theorem radixCarry_eq_zero_iff_forall_radixCarryAt {b : ℕ} (hb : 2 ≤ b) (m n : ℕ) :
    Nat.radixCarry b m n = 0 ↔ ∀ i : ℕ, radixCarryAt b m n i = 0 := by
  have hlog : Nat.log b (m + n) ≤ Nat.log b (m + n) + 1 := Nat.le_succ _
  rw [radixCarry_eq_sum_radixCarryAt hb hlog, Finset.sum_eq_zero_iff]
  constructor
  · intro h i
    by_cases hi : i < Nat.log b (m + n) + 1
    · exact h i (Finset.mem_range.mpr hi)
    · apply radixCarryAt_eq_zero_of_add_lt
      have h1 : m + n < b ^ (Nat.log b (m + n) + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < b) (m + n)
      have hpow : b ^ (Nat.log b (m + n) + 1) ≤ b ^ (i + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact lt_of_lt_of_le h1 hpow
  · intro h i _
    exact h i

theorem isCarryFree_iff_forall_radixCarryAt {b m n : ℕ} :
    Nat.IsCarryFree b m n ↔ 2 ≤ b ∧ ∀ i : ℕ, radixCarryAt b m n i = 0 := by
  rw [Nat.isCarryFree_iff]
  constructor
  · rintro ⟨hb, hrc⟩
    exact ⟨hb, (radixCarry_eq_zero_iff_forall_radixCarryAt hb m n).mp hrc⟩
  · rintro ⟨hb, hall⟩
    exact ⟨hb, (radixCarry_eq_zero_iff_forall_radixCarryAt hb m n).mpr hall⟩

/-! ## Kummer Valuations, Lucas Congruences, and Glaisher Counts -/

/-- Kummer's theorem in per-digit carry-sum form using `Nat.factorization`. -/
theorem kummerPrimeValuation_choose_eq_carrySum {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    (n.choose k).factorization p =
      ∑ i ∈ Finset.range (Nat.log p n + 1), radixCarryAt p k (n - k) i := by
  rw [Nat.factorization_choose_eq_radixCarry hp hkn]
  have hlog : Nat.log p (k + (n - k)) ≤ Nat.log p n + 1 := by
    rw [Nat.add_sub_cancel' hkn]
    exact Nat.le_succ _
  exact radixCarry_eq_sum_radixCarryAt hp.two_le hlog

/-- Kummer's theorem in per-digit carry-sum form using `padicValNat`. -/
theorem padicValNat_choose_eq_carrySum {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    padicValNat p (n.choose k) =
      ∑ i ∈ Finset.range (Nat.log p n + 1), radixCarryAt p k (n - k) i := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact kummerPrimeValuation_choose_eq_carrySum hp hkn

theorem padicValNat_choose_eq_radixCarry {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    padicValNat p (n.choose k) = Nat.radixCarry p k (n - k) := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp,
    Nat.factorization_choose_eq_radixCarry hp hkn]

/-- Lucas's congruence for binomial coefficients over `T` base-`p` digits. -/
theorem kummerLucas_choose_modEq_prod_digits {p n k T : ℕ} (hp : p.Prime)
    (hn : n < p ^ T) (hk : k < p ^ T) :
    n.choose k ≡ ∏ i ∈ Finset.range T, (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact Choose.choose_modEq_prod_range_choose_nat hn hk

theorem kummerLucas_choose_modEq_prod_digits_of_le {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    n.choose k ≡
      ∏ i ∈ Finset.range (Nat.log p n + 1),
        (n / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
  have hn : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  exact kummerLucas_choose_modEq_prod_digits hp hn (lt_of_le_of_lt hkn hn)

theorem not_isDigitDominating_iff_exists_digit_choose_zero {b k n : ℕ} :
    ¬ Nat.IsDigitDominating b k n ↔
      ∃ i : ℕ, (n / b ^ i % b).choose (k / b ^ i % b) = 0 := by
  rw [Nat.isDigitDominating_iff, not_forall]
  refine exists_congr fun i ↦ ?_
  rw [not_le, Nat.choose_eq_zero_iff]

theorem radixCarry_pos_iff_exists_digit_choose_zero {b k n : ℕ} (hb : 2 ≤ b) (hkn : k ≤ n) :
    0 < Nat.radixCarry b k (n - k) ↔
      ∃ i : ℕ, (n / b ^ i % b).choose (k / b ^ i % b) = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← isDigitDominating_iff_radixCarry_zero hb hkn]
  exact not_isDigitDominating_iff_exists_digit_choose_zero

theorem radixCarry_add_pos_iff_exists_digit_choose_zero {b m n : ℕ} (hb : 2 ≤ b) :
    0 < Nat.radixCarry b m n ↔
      ∃ i : ℕ, ((m + n) / b ^ i % b).choose (m / b ^ i % b) = 0 := by
  have hle : m ≤ m + n := Nat.le_add_right m n
  have hsub : m + n - m = n := Nat.add_sub_cancel_left m n
  simpa only [hsub] using radixCarry_pos_iff_exists_digit_choose_zero hb hle

private theorem prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    constructor
    · rintro (ha | ⟨i, hi, hid⟩)
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
    · rintro ⟨i, hi, hid⟩
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | his
      · exact Or.inl hid
      · exact Or.inr ⟨i, his, hid⟩

/-- Bounded version of Lucas's digit product divisibility criterion. -/
theorem prime_dvd_choose_iff_exists_digit_choose_zero {p n k T : ℕ} (hp : p.Prime)
    (hn : n < p ^ T) (hk : k < p ^ T) :
    p ∣ n.choose k ↔ ∃ i ∈ Finset.range T, (n / p ^ i % p).choose (k / p ^ i % p) = 0 := by
  have hluc := kummerLucas_choose_modEq_prod_digits hp hn hk
  have hdvd : p ∣ ∏ i ∈ Finset.range T, (n / p ^ i % p).choose (k / p ^ i % p) ↔
      ∃ i ∈ Finset.range T, (n / p ^ i % p).choose (k / p ^ i % p) = 0 := by
    rw [prime_dvd_finset_prod_iff hp]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro hdvd'
      by_contra hne
      have hle : k / p ^ i % p ≤ n / p ^ i % p := by
        by_contra hlt
        exact hne (Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt))
      set a := n / p ^ i % p
      set c := k / p ^ i % p
      have hfac_dvd : a.choose c ∣ Nat.factorial a := by
        refine ⟨Nat.factorial c * Nat.factorial (a - c), ?_⟩
        have hmul := Nat.choose_mul_factorial_mul_factorial hle
        rw [← hmul, mul_assoc]
      have hpf : p ∣ Nat.factorial a := dvd_trans hdvd' hfac_dvd
      have hpa : p ≤ a := (Nat.Prime.dvd_factorial hp).mp hpf
      exact Nat.not_lt_of_ge hpa (Nat.mod_lt _ hp.pos)
    · intro h0
      rw [h0]
      exact dvd_zero p
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    have h0 : (∏ i ∈ Finset.range T, (n / p ^ i % p).choose (k / p ^ i % p)) ≡ 0 [MOD p] :=
      hluc.symm.trans h
    exact hdvd.mp (Nat.modEq_zero_iff_dvd.mp h0)
  · intro h
    exact hluc.trans (Nat.modEq_zero_iff_dvd.mpr (hdvd.mpr h))

private def digitDominatedResidues (b n T : ℕ) : Finset ℕ :=
  (Finset.range (b ^ T)).filter (fun k ↦ Nat.IsDigitDominatingUpTo b k n T)

private theorem mem_digitDominatedResidues {b n T k : ℕ} :
    k ∈ digitDominatedResidues b n T ↔ k < b ^ T ∧ Nat.IsDigitDominatingUpTo b k n T := by
  simp only [digitDominatedResidues, Finset.mem_filter, Finset.mem_range]

private theorem digitDominatedResidues_zero (b n : ℕ) :
    digitDominatedResidues b n 0 = {0} := by
  ext k
  simp only [mem_digitDominatedResidues, pow_zero, Nat.lt_one_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, _⟩; rfl
  · rintro rfl; exact ⟨rfl, Nat.isDigitDominatingUpTo_zero b 0 n⟩

private theorem digitDominatedResidues_succ {b : ℕ} (hb : 1 ≤ b) (n T : ℕ) :
    digitDominatedResidues b n (T + 1) =
      (digitDominatedResidues b n T ×ˢ Finset.range (n / b ^ T % b + 1)).image
        (fun p ↦ p.1 + p.2 * b ^ T) := by
  have hpow : 0 < b ^ T := pow_pos hb T
  ext r
  simp only [mem_digitDominatedResidues, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hr, hdom⟩
    rw [Nat.isDigitDominatingUpTo_succ_iff] at hdom
    refine ⟨r % b ^ T, r / b ^ T, ⟨⟨Nat.mod_lt r hpow, ?_⟩, ?_⟩, ?_⟩
    · exact (Nat.isDigitDominatingUpTo_mod_pow_left_iff b r n T).mpr hdom.1
    · have hdiv : r / b ^ T < b := by
        rw [Nat.div_lt_iff_lt_mul hpow]
        simpa only [pow_succ, mul_comm] using hr
      have hmod : r / b ^ T % b = r / b ^ T := Nat.mod_eq_of_lt hdiv
      have hle : r / b ^ T ≤ n / b ^ T % b := by
        simpa only [hmod] using hdom.2
      exact Nat.lt_succ_of_le hle
    · have := Nat.div_add_mod r (b ^ T)
      linarith [mul_comm (b ^ T) (r / b ^ T)]
  · rintro ⟨k, d, ⟨⟨hk, hdom⟩, hd⟩, rfl⟩
    have hd_lt_b : d < b := by
      have : n / b ^ T % b < b := Nat.mod_lt _ hb
      omega
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      nlinarith
    · rw [Nat.isDigitDominatingUpTo_succ_iff]
      constructor
      · have hmod : (k + d * b ^ T) % b ^ T = k := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
        rw [← Nat.isDigitDominatingUpTo_mod_pow_left_iff b (k + d * b ^ T) n T, hmod]
        exact hdom
      · have hdiv : (k + d * b ^ T) / b ^ T = d := by
          rw [Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hk, zero_add]
        rw [hdiv, Nat.mod_eq_of_lt hd_lt_b]
        omega

private theorem card_digitDominatedResidues {b : ℕ} (hb : 1 ≤ b) (n T : ℕ) :
    (digitDominatedResidues b n T).card = ∏ i ∈ Finset.range T, (n / b ^ i % b + 1) := by
  induction T with
  | zero =>
    rw [digitDominatedResidues_zero, Finset.card_singleton, Finset.range_zero, Finset.prod_empty]
  | succ T ih =>
    have hpow : 0 < b ^ T := pow_pos hb T
    rw [digitDominatedResidues_succ hb, Finset.card_image_of_injOn]
    · rw [Finset.card_product, ih, Finset.card_range, Finset.prod_range_succ]
    · rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_digitDominatedResidues,
        Finset.mem_range] at h₁ h₂
      have hk : k₁ = k₂ := by
        have hmod := congr_arg (· % b ^ T) heq
        simpa only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1.1,
          Nat.mod_eq_of_lt h₂.1.1] using hmod
      have hd : d₁ = d₂ := by
        have hdiv := congr_arg (· / b ^ T) heq
        simpa only [Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt h₁.1.1,
          Nat.div_eq_of_lt h₂.1.1, zero_add] using hdiv
      exact Prod.ext hk hd

private theorem isDigitDominating_zero_base_iff (k n : ℕ) :
    Nat.IsDigitDominating 0 k n ↔ k ≤ n := by
  rw [Nat.isDigitDominating_iff]
  constructor
  · intro h
    simpa only [pow_zero, Nat.div_one, Nat.mod_zero] using h 0
  · intro hkn i
    cases i with
    | zero => simpa only [pow_zero, Nat.div_one, Nat.mod_zero] using hkn
    | succ j => simp only [zero_pow (Nat.succ_ne_zero j), Nat.div_zero, Nat.mod_zero, le_rfl]

private theorem isDigitDominating_one_base (k n : ℕ) :
    Nat.IsDigitDominating 1 k n := by
  rw [Nat.isDigitDominating_iff]
  intro i
  simp only [one_pow, Nat.div_one, Nat.mod_one, le_rfl]

/-- Computable scoped decidability instance for `Nat.IsDigitDominating`. -/
scoped instance instDecidableIsDigitDominating (b k n : ℕ) :
    Decidable (Nat.IsDigitDominating b k n) :=
  if hb0 : b = 0 then
    decidable_of_iff (k ≤ n) (by subst hb0; exact (isDigitDominating_zero_base_iff k n).symm)
  else if hb1 : b = 1 then
    isTrue (by subst hb1; exact isDigitDominating_one_base k n)
  else
    have hb2 : 1 < b := by omega
    have hk : k < b ^ k := Nat.lt_pow_self hb2
    decidable_of_iff (Nat.IsDigitDominatingUpTo b k n k)
      (Nat.isDigitDominating_iff_isDigitDominatingUpTo hk).symm

/-- Glaisher/Kummer count of `k < b ^ T` digit-dominated by `n` in base `b`. -/
theorem card_filter_isDigitDominating_range {b : ℕ} (hb : 1 ≤ b) (n T : ℕ)
    [DecidablePred (fun k ↦ Nat.IsDigitDominating b k n)] :
    #{k ∈ Finset.range (b ^ T) | Nat.IsDigitDominating b k n} =
      ∏ i ∈ Finset.range T, (n / b ^ i % b + 1) := by
  rw [← card_digitDominatedResidues hb n T]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, mem_digitDominatedResidues]
  constructor
  · rintro ⟨hk, hdom⟩
    exact ⟨hk, (Nat.isDigitDominating_iff_isDigitDominatingUpTo hk).mp hdom⟩
  · rintro ⟨hk, hdom⟩
    exact ⟨hk, (Nat.isDigitDominating_iff_isDigitDominatingUpTo hk).mpr hdom⟩

/-- Glaisher/Kummer count specialized to prime `p`. -/
theorem glaisher_count_isDigitDominating {p n T : ℕ} (hp : p.Prime)
    [DecidablePred (fun k ↦ Nat.IsDigitDominating p k n)] :
    #{k ∈ Finset.range (p ^ T) | Nat.IsDigitDominating p k n} =
      ∏ i ∈ Finset.range T, (n / p ^ i % p + 1) :=
  card_filter_isDigitDominating_range hp.one_le n T

theorem glaisher_card_not_dvd_choose {p n T : ℕ} (hp : p.Prime) :
    #{k ∈ Finset.range (p ^ T) | ¬ p ∣ n.choose k} =
      ∏ i ∈ Finset.range T, (n / p ^ i % p + 1) := by
  rw [← glaisher_count_isDigitDominating hp]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hndvd⟩
    have hkn : k ≤ n := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt)] at hndvd
      exact hndvd (dvd_zero p)
    exact ⟨hk, (Nat.Prime.not_dvd_choose_iff_isDigitDominating hp hkn).mp hndvd⟩
  · rintro ⟨hk, hdom⟩
    have hkn : k ≤ n := hdom.le hp.two_le
    exact ⟨hk, (Nat.Prime.not_dvd_choose_iff_isDigitDominating hp hkn).mpr hdom⟩

theorem glaisher_card_not_dvd_choose_Iic {p n : ℕ} (hp : p.Prime) :
    #{k ∈ Finset.Iic n | ¬ p ∣ n.choose k} =
      ∏ i ∈ Finset.range (Nat.log p n + 1), (n / p ^ i % p + 1) := by
  have hn : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [← glaisher_card_not_dvd_choose hp]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]
  constructor
  · rintro ⟨hkn, hndvd⟩
    exact ⟨lt_of_le_of_lt hkn hn, hndvd⟩
  · rintro ⟨_, hndvd⟩
    refine ⟨?_, hndvd⟩
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt)] at hndvd
    exact hndvd (dvd_zero p)

/-! ## Unbundled and Bundled Partial Orders on `ℕ` via Digit Dominance -/

/-- Unbundled partial order `IsPartialOrder ℕ (Nat.IsDigitDominating b)` for base `b ≥ 2`. -/
theorem isDigitDominating_partialOrder_baseP {b : ℕ} (hb : 2 ≤ b) :
    IsPartialOrder ℕ (Nat.IsDigitDominating b) where
  refl := Nat.IsDigitDominating.refl b
  trans _ _ _ := Nat.IsDigitDominating.trans
  antisymm _ _ := Nat.IsDigitDominating.antisymm hb

theorem isDigitDominating_partialOrder_of_prime {p : ℕ} (hp : p.Prime) :
    IsPartialOrder ℕ (Nat.IsDigitDominating p) :=
  isDigitDominating_partialOrder_baseP hp.two_le

/-- Non-instance bundled `PartialOrder ℕ` induced by base-`b` digit dominance (`b ≥ 2`).
Kept strictly as a `def` (never a global `instance`) to avoid overlapping `ℕ`'s canonical order. -/
@[instance_reducible]
def digitDominatingPartialOrder {b : ℕ} (hb : 2 ≤ b) : PartialOrder ℕ where
  le := Nat.IsDigitDominating b
  lt k n := Nat.IsDigitDominating b k n ∧ ¬ Nat.IsDigitDominating b n k
  le_refl := Nat.IsDigitDominating.refl b
  le_trans _ _ _ := Nat.IsDigitDominating.trans
  le_antisymm _ _ := Nat.IsDigitDominating.antisymm hb
  lt_iff_le_not_ge _ _ := Iff.rfl

theorem digitDominatingPartialOrder_le_iff_isDigitDominating {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) :
    (digitDominatingPartialOrder hb).le k n ↔ Nat.IsDigitDominating b k n := by
  unfold digitDominatingPartialOrder
  rfl

theorem digitDominatingPartialOrder_le_iff {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) :
    (digitDominatingPartialOrder hb).le k n ↔ ∀ i : ℕ, k / b ^ i % b ≤ n / b ^ i % b := by
  rw [digitDominatingPartialOrder_le_iff_isDigitDominating, Nat.isDigitDominating_iff]

theorem digitDominatingPartialOrder_lt_iff {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) :
    (digitDominatingPartialOrder hb).lt k n ↔
      (∀ i : ℕ, k / b ^ i % b ≤ n / b ^ i % b) ∧ ∃ i : ℕ, k / b ^ i % b < n / b ^ i % b := by
  have hlt : (digitDominatingPartialOrder hb).lt k n ↔
      (digitDominatingPartialOrder hb).le k n ∧ ¬ (digitDominatingPartialOrder hb).le n k :=
    (digitDominatingPartialOrder hb).lt_iff_le_not_ge k n
  rw [hlt, digitDominatingPartialOrder_le_iff, digitDominatingPartialOrder_le_iff, not_forall]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
  exact not_le

theorem digitDominatingPartialOrder_le_implies_nat_le {b : ℕ} (hb : 2 ≤ b) {k n : ℕ}
    (h : (digitDominatingPartialOrder hb).le k n) : k ≤ n :=
  ((digitDominatingPartialOrder_le_iff_isDigitDominating hb k n).mp h).le hb

/-- Subtraction symmetry of digit dominance: if `k ⪯_b n` (`b ≥ 2`), then `n - k ⪯_b n`. -/
theorem isDigitDominating_sub_of_isDigitDominating {b k n : ℕ} (hb : 2 ≤ b)
    (h : Nat.IsDigitDominating b k n) : Nat.IsDigitDominating b (n - k) n := by
  have hkn : k ≤ n := h.le hb
  have hcf : Nat.IsCarryFree b k (n - k) := (Nat.isCarryFree_sub_iff_isDigitDominating hb hkn).mpr h
  have hcf' : Nat.IsCarryFree b (n - k) (n - (n - k)) := by
    rw [Nat.sub_sub_self hkn]
    exact hcf.symm
  exact (Nat.isCarryFree_sub_iff_isDigitDominating hb (Nat.sub_le n k)).mp hcf'

theorem isDigitDominating_sub_iff {b k n : ℕ} (hb : 2 ≤ b) (hkn : k ≤ n) :
    Nat.IsDigitDominating b (n - k) n ↔ Nat.IsDigitDominating b k n := by
  constructor
  · intro h
    have h' := isDigitDominating_sub_of_isDigitDominating hb h
    rwa [Nat.sub_sub_self hkn] at h'
  · exact isDigitDominating_sub_of_isDigitDominating hb

/-! ## `ℝ≥0` Kummer Valuation Norms and Residue Density Weights -/

/-- Nonnegative real `p`-adic binomial valuation norm `p^{-v_p(C(n, k))}` in `ℝ≥0`. -/
noncomputable def pAdicBinomialNorm (p n k : ℕ) : ℝ≥0 :=
  ((p : ℝ≥0)⁻¹) ^ ((n.choose k).factorization p)

/-- Normal form of `pAdicBinomialNorm p n k` as `((p : ℝ≥0) ^ v_p(C(n, k)))⁻¹`. -/
theorem pAdicBinomialNorm_def (p n k : ℕ) :
    pAdicBinomialNorm p n k = ((p : ℝ≥0) ^ ((n.choose k).factorization p))⁻¹ := by
  unfold pAdicBinomialNorm; rw [inv_pow]

theorem pAdicBinomialNorm_eq_inv_pow (p n k : ℕ) :
    pAdicBinomialNorm p n k = ((p : ℝ≥0)⁻¹) ^ ((n.choose k).factorization p) := by
  unfold pAdicBinomialNorm; rfl

theorem pAdicBinomialNorm_eq_inv_pow_radixCarry {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    pAdicBinomialNorm p n k = ((p : ℝ≥0)⁻¹) ^ (Nat.radixCarry p k (n - k)) := by
  rw [pAdicBinomialNorm_eq_inv_pow, Nat.factorization_choose_eq_radixCarry hp hkn]

theorem pAdicBinomialNorm_eq_inv_pow_carrySum {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    pAdicBinomialNorm p n k =
      ((p : ℝ≥0)⁻¹) ^ (∑ i ∈ Finset.range (Nat.log p n + 1), radixCarryAt p k (n - k) i) := by
  rw [pAdicBinomialNorm_eq_inv_pow, kummerPrimeValuation_choose_eq_carrySum hp hkn]

theorem pAdicBinomialNorm_eq_prod_carryAt {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    pAdicBinomialNorm p n k =
      ∏ i ∈ Finset.range (Nat.log p n + 1), ((p : ℝ≥0)⁻¹) ^ (radixCarryAt p k (n - k) i) := by
  rw [pAdicBinomialNorm_eq_inv_pow_carrySum hp hkn, Finset.prod_pow_eq_pow_sum]

theorem pAdicBinomialNorm_le_one (p n k : ℕ) : pAdicBinomialNorm p n k ≤ 1 := by
  rw [pAdicBinomialNorm_eq_inv_pow]
  by_cases hp : p.Prime
  · have hpinv : (p : ℝ≥0)⁻¹ ≤ 1 := by
      rw [← one_div]; exact div_le_self zero_le_one (by exact_mod_cast hp.one_le)
    exact pow_le_one₀ zero_le hpinv
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]

theorem pAdicBinomialNorm_pos (p n k : ℕ) : 0 < pAdicBinomialNorm p n k := by
  rw [pAdicBinomialNorm_eq_inv_pow]
  by_cases hp : p.Prime
  · exact pow_pos (inv_pos.mpr (by exact_mod_cast hp.pos)) _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]; exact zero_lt_one

theorem pAdicBinomialNorm_symm {p n k : ℕ} (hkn : k ≤ n) :
    pAdicBinomialNorm p n (n - k) = pAdicBinomialNorm p n k := by
  rw [pAdicBinomialNorm_eq_inv_pow, pAdicBinomialNorm_eq_inv_pow, Nat.choose_symm hkn]

theorem pAdicBinomialNorm_eq_one_iff_isDigitDominating {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    pAdicBinomialNorm p n k = 1 ↔ Nat.IsDigitDominating p k n := by
  rw [pAdicBinomialNorm_eq_inv_pow_radixCarry hp hkn,
    isDigitDominating_iff_radixCarry_zero hp.two_le hkn]
  have hpinv_lt : (p : ℝ≥0)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  have hpinv_ne : (p : ℝ≥0)⁻¹ ≠ 1 := ne_of_lt hpinv_lt
  constructor
  · intro h
    by_contra hne
    have hpow := pow_eq_one_iff_of_nonneg (a := (p : ℝ≥0)⁻¹) zero_le hne
    exact hpinv_ne (hpow.mp h)
  · intro h
    rw [h, pow_zero]

theorem pAdicBinomialNorm_lt_one_iff_radixCarry_pos {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    pAdicBinomialNorm p n k < 1 ↔ 0 < Nat.radixCarry p k (n - k) := by
  rw [pAdicBinomialNorm_eq_inv_pow_radixCarry hp hkn]
  have hpinv_lt : (p : ℝ≥0)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  constructor
  · intro h
    by_contra h0
    have hrc : Nat.radixCarry p k (n - k) = 0 := by omega
    rw [hrc, pow_zero] at h
    exact lt_irrefl (1 : ℝ≥0) h
  · intro hpos
    exact pow_lt_one₀ zero_le hpinv_lt (Nat.pos_iff_ne_zero.mp hpos)

theorem prime_not_dvd_choose_iff_isCarryFree_and_norm_one {p n k : ℕ}
    (hp : p.Prime) (hkn : k ≤ n) :
    ¬ p ∣ n.choose k ↔ Nat.IsCarryFree p k (n - k) ∧ pAdicBinomialNorm p n k = 1 := by
  rw [Nat.Prime.not_dvd_choose_iff_isCarryFree hp hkn,
    pAdicBinomialNorm_eq_one_iff_isDigitDominating hp hkn,
    Nat.isCarryFree_sub_iff_isDigitDominating hp.two_le hkn]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩

/-- Additive Kummer digit-sum identity for `Nat.radixCarry` cast into `ℝ≥0`. -/
theorem sub_one_mul_radixCarry_add_sum_digits_nnreal (b m n : ℕ) :
    ((b : ℝ≥0) - 1) * (Nat.radixCarry b m n : ℝ≥0) + ((Nat.digits b (m + n)).sum : ℝ≥0) =
      ((Nat.digits b m).sum : ℝ≥0) + ((Nat.digits b n).sum : ℝ≥0) := by
  have hnat := Nat.sub_one_mul_radixCarry_add_sum_digits_add b m n
  have hcast := congr_arg (fun x : ℕ ↦ (x : ℝ≥0)) hnat
  simp only [Nat.cast_add, Nat.cast_mul] at hcast
  rw [Nat.cast_tsub, Nat.cast_one] at hcast
  exact hcast

/-- Additive Kummer digit-sum identity for binomial prime valuations cast into `ℝ≥0`. -/
theorem sub_one_mul_factorization_choose_nnreal {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    ((p : ℝ≥0) - 1) * ((n.choose k).factorization p : ℝ≥0) + ((Nat.digits p n).sum : ℝ≥0) =
      ((Nat.digits p k).sum : ℝ≥0) + ((Nat.digits p (n - k)).sum : ℝ≥0) := by
  rw [Nat.factorization_choose_eq_radixCarry hp hkn]
  simpa only [Nat.add_sub_cancel' hkn] using
    sub_one_mul_radixCarry_add_sum_digits_nnreal p k (n - k)

theorem pAdicBinomialNorm_pow_sub_one_mul_nnreal {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    pAdicBinomialNorm p n k ^ (p - 1) *
        (p : ℝ≥0) ^ ((Nat.digits p k).sum + (Nat.digits p (n - k)).sum) =
      (p : ℝ≥0) ^ (Nat.digits p n).sum := by
  have hnat : (p - 1) * (n.choose k).factorization p + (Nat.digits p n).sum =
      (Nat.digits p k).sum + (Nat.digits p (n - k)).sum := by
    have h := Nat.sub_one_mul_factorization_choose_add_add_sum_digits hp k (n - k)
    rwa [Nat.add_sub_cancel' hkn] at h
  rw [pAdicBinomialNorm_eq_inv_pow, ← pow_mul, mul_comm ((n.choose k).factorization p) (p - 1),
    ← hnat, pow_add, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)), one_mul]

/-- Adelic product formula in `ℝ≥0`: the product of `pAdicBinomialNorm p n k` over `p ≤ n`
recovers `(n.choose k : ℝ≥0)⁻¹`. -/
theorem prod_pAdicBinomialNorm_eq_inv_choose {n k : ℕ} (hkn : k ≤ n) :
    ∏ p ∈ Finset.range (n + 1), pAdicBinomialNorm p n k = ((n.choose k : ℝ≥0))⁻¹ := by
  have hprod : ∏ p ∈ Finset.range (n + 1), p ^ (n.choose k).factorization p = n.choose k :=
    Nat.prod_pow_factorization_choose n k hkn
  calc
    ∏ p ∈ Finset.range (n + 1), pAdicBinomialNorm p n k
      = ∏ p ∈ Finset.range (n + 1), (((p ^ (n.choose k).factorization p : ℕ) : ℝ≥0))⁻¹ := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [pAdicBinomialNorm_def, Nat.cast_pow]
    _ = (∏ p ∈ Finset.range (n + 1), ((p ^ (n.choose k).factorization p : ℕ) : ℝ≥0))⁻¹ := by
          rw [Finset.prod_inv_distrib]
    _ = ((∏ p ∈ Finset.range (n + 1), p ^ (n.choose k).factorization p : ℕ) : ℝ≥0)⁻¹ := by
          rw [Nat.cast_prod]
    _ = ((n.choose k : ℝ≥0))⁻¹ := by rw [hprod]

/-- Density weight in `ℝ≥0` of base-`b` `T`-digit dominating residues for `k`. -/
noncomputable def radixCarryDensityWeight (b k T : ℕ) : ℝ≥0 :=
  ((Nat.digitDominatingResidues b k T).card : ℝ≥0) / ((b ^ T : ℕ) : ℝ≥0)

/-- Evaluation equation for `radixCarryDensityWeight`. -/
@[grind =]
theorem radixCarryDensityWeight_apply (b k T : ℕ) :
    radixCarryDensityWeight b k T =
      ((Nat.digitDominatingResidues b k T).card : ℝ≥0) / (b : ℝ≥0) ^ T := by
  unfold radixCarryDensityWeight; rw [Nat.cast_pow]

@[simp]
theorem radixCarryDensityWeight_zero (b k : ℕ) :
    radixCarryDensityWeight b k 0 = 1 := by
  simp [radixCarryDensityWeight_apply, Nat.digitDominatingResidues_zero]

theorem radixCarryDensityWeight_eq_prod {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    radixCarryDensityWeight b k T =
      ∏ i ∈ Finset.range T, ((b - k / b ^ i % b : ℕ) : ℝ≥0) / (b : ℝ≥0) := by
  rw [radixCarryDensityWeight_apply, Nat.card_digitDominatingResidues hb k T, Nat.cast_prod]
  have hpow : (b : ℝ≥0) ^ T = ∏ _i ∈ Finset.range T, (b : ℝ≥0) := by rw [Finset.pow_eq_prod_const]
  rw [hpow, Finset.prod_div_distrib]

theorem radixCarryDensityWeight_eq_prod_one_sub {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    radixCarryDensityWeight b k T =
      ∏ i ∈ Finset.range T, (1 - ((k / b ^ i % b : ℕ) : ℝ≥0) / (b : ℝ≥0)) := by
  rw [radixCarryDensityWeight_eq_prod hb]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hb0 : (b : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Nat.cast_tsub, NNReal.sub_div, div_self hb0]

theorem radixCarryDensityWeight_pos {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    0 < radixCarryDensityWeight b k T := by
  rw [radixCarryDensityWeight_apply]
  exact div_pos (by exact_mod_cast Nat.card_digitDominatingResidues_pos hb k T)
    (pow_pos (by exact_mod_cast hb) T)

theorem radixCarryDensityWeight_le_one (b k T : ℕ) :
    radixCarryDensityWeight b k T ≤ 1 := by
  rw [radixCarryDensityWeight_apply]
  by_cases hpow : b ^ T = 0
  · have hcast : (b : ℝ≥0) ^ T = 0 := by rw [← Nat.cast_pow, hpow, Nat.cast_zero]
    rw [hcast, div_zero]; exact zero_le_one
  · have hsub : Nat.digitDominatingResidues b k T ⊆ Finset.range (b ^ T) := fun r hr ↦
      Finset.mem_range.mpr (Nat.mem_digitDominatingResidues.mp hr).1
    have hcard : (Nat.digitDominatingResidues b k T).card ≤ b ^ T := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    have hden : (0 : ℝ≥0) < (b : ℝ≥0) ^ T := by
      rw [← Nat.cast_pow]; exact_mod_cast Nat.pos_of_ne_zero hpow
    rw [div_le_one hden, ← Nat.cast_pow]; exact_mod_cast hcard

theorem radixCarryDensityWeight_antitone (b k : ℕ) :
    Antitone (radixCarryDensityWeight b k) := by
  apply antitone_nat_of_succ_le; intro T
  by_cases hb : 1 ≤ b
  · rw [radixCarryDensityWeight_eq_prod hb, radixCarryDensityWeight_eq_prod hb,
      Finset.prod_range_succ]
    have hle : ((b - k / b ^ T % b : ℕ) : ℝ≥0) / (b : ℝ≥0) ≤ 1 :=
      (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast Nat.sub_le b (k / b ^ T % b))
    exact mul_le_of_le_one_right zero_le hle
  · have hb0 : b = 0 := by omega
    subst hb0
    simp only [radixCarryDensityWeight_apply, Nat.cast_zero, zero_pow (Nat.succ_ne_zero T),
      div_zero, zero_le]

theorem radixCarryDensityWeight_eq_one_iff {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    radixCarryDensityWeight b k T = 1 ↔ b ^ T ∣ k := by
  have hpow_pos : 0 < b ^ T := pow_pos hb T
  have hden_ne : (b : ℝ≥0) ^ T ≠ 0 := by
    rw [← Nat.cast_pow]; exact_mod_cast Nat.ne_of_gt hpow_pos
  have hsub : Nat.digitDominatingResidues b k T ⊆ Finset.range (b ^ T) := fun r hr ↦
    Finset.mem_range.mpr (Nat.mem_digitDominatingResidues.mp hr).1
  rw [radixCarryDensityWeight_apply, div_eq_one_iff_eq hden_ne, ← Nat.cast_pow, Nat.cast_inj]
  constructor
  · intro hcard
    have heq : Nat.digitDominatingResidues b k T = Finset.range (b ^ T) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
    have h0mem : 0 ∈ Nat.digitDominatingResidues b k T := by
      rw [heq]; exact Finset.mem_range.mpr hpow_pos
    have hmod0 : k % b ^ T ≤ 0 % b ^ T :=
      (Nat.mem_digitDominatingResidues.mp h0mem).2.mod_le
    rw [Nat.zero_mod, Nat.le_zero] at hmod0
    exact Nat.dvd_of_mod_eq_zero hmod0
  · intro hdvd
    have hmod0 : k % b ^ T = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have heq : Nat.digitDominatingResidues b k T = Finset.range (b ^ T) := by
      apply Finset.Subset.antisymm hsub; intro r hr
      rw [Nat.mem_digitDominatingResidues]
      refine ⟨Finset.mem_range.mp hr, ?_⟩
      rw [← Nat.isDigitDominatingUpTo_mod_pow_left_iff b k r T, hmod0,
        Nat.isDigitDominatingUpTo_iff]
      intro i _; simp
    rw [heq, Finset.card_range]

/-- CRT density weight in `ℝ≥0` across primes in `S` with truncation exponents `e p`. -/
noncomputable def crtDigitDomDensity (S : Finset ℕ) (e : ℕ → ℕ) (k : ℕ) : ℝ≥0 :=
  ((Nat.crtDigitDominatingResidues S e k).card : ℝ≥0) / ((∏ p ∈ S, p ^ e p : ℕ) : ℝ≥0)

/-- Evaluation equation for `crtDigitDomDensity`. -/
@[grind =]
theorem crtDigitDomDensity_apply (S : Finset ℕ) (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDomDensity S e k =
      ((Nat.crtDigitDominatingResidues S e k).card : ℝ≥0) / ∏ p ∈ S, (p : ℝ≥0) ^ e p := by
  unfold crtDigitDomDensity; rw [Nat.cast_prod]; congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [Nat.cast_pow]

@[simp]
theorem crtDigitDomDensity_empty (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDomDensity ∅ e k = 1 := by
  simp [crtDigitDomDensity_apply, Nat.crtDigitDominatingResidues_empty]

@[simp]
theorem crtDigitDomDensity_singleton (p : ℕ) (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDomDensity {p} e k = radixCarryDensityWeight p k (e p) := by
  simp [crtDigitDomDensity_apply, radixCarryDensityWeight_apply,
    Nat.crtDigitDominatingResidues_singleton]

/-- Multiplicative CRT product formula in `ℝ≥0` for `crtDigitDomDensity`. -/
theorem crtDigitDomDensity_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDomDensity S e k = ∏ p ∈ S, radixCarryDensityWeight p k (e p) := by
  rw [crtDigitDomDensity_apply, Nat.card_crtDigitDominatingResidues hS e k]
  have hnum :
      ((∏ p ∈ S, ∏ i ∈ Finset.range (e p), (p - k / p ^ i % p) : ℕ) : ℝ≥0) =
        ∏ p ∈ S, ((Nat.digitDominatingResidues p k (e p)).card : ℝ≥0) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.card_digitDominatingResidues (hS p hp).one_le k (e p)]
  rw [hnum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [radixCarryDensityWeight_apply]

theorem crtDigitDomDensity_eq_double_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDomDensity S e k =
      ∏ p ∈ S, ∏ i ∈ Finset.range (e p), ((p - k / p ^ i % p : ℕ) : ℝ≥0) / (p : ℝ≥0) := by
  rw [crtDigitDomDensity_eq_prod hS]
  refine Finset.prod_congr rfl fun p hp ↦ radixCarryDensityWeight_eq_prod (hS p hp).one_le k (e p)

theorem crtDigitDomDensity_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) (k : ℕ) :
    0 < crtDigitDomDensity S e k := by
  rw [crtDigitDomDensity_eq_prod hS]
  exact Finset.prod_pos fun p hp ↦ radixCarryDensityWeight_pos (hS p hp).one_le k (e p)

theorem crtDigitDomDensity_le_one (S : Finset ℕ) (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDomDensity S e k ≤ 1 := by
  rw [crtDigitDomDensity_apply]
  have hprod_cast : ∏ p ∈ S, (p : ℝ≥0) ^ e p = ((∏ p ∈ S, p ^ e p : ℕ) : ℝ≥0) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [Nat.cast_pow]
  rw [hprod_cast]
  by_cases hM : ∏ p ∈ S, p ^ e p = 0
  · rw [hM, Nat.cast_zero, div_zero]; exact zero_le_one
  · have hsub : Nat.crtDigitDominatingResidues S e k ⊆ Finset.range (∏ p ∈ S, p ^ e p) :=
      fun r hr ↦ Finset.mem_range.mpr (Nat.mem_crtDigitDominatingResidues.mp hr).1
    have hcard : (Nat.crtDigitDominatingResidues S e k).card ≤ ∏ p ∈ S, p ^ e p := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hM)).mpr (by exact_mod_cast hcard)

theorem crtDigitDomDensity_eq_one_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDomDensity S e k = 1 ↔ ∀ p ∈ S, p ^ e p ∣ k := by
  rw [crtDigitDomDensity_eq_prod hS]
  constructor
  · intro hprod p hp
    rw [← radixCarryDensityWeight_eq_one_iff (hS p hp).one_le k (e p)]; by_contra hne
    have hlt := lt_of_le_of_ne (radixCarryDensityWeight_le_one p k (e p)) hne
    have hprod_lt : ∏ q ∈ S, radixCarryDensityWeight q k (e q) < ∏ _q ∈ S, (1 : ℝ≥0) :=
      Finset.prod_lt_prod₀
        (fun q hq ↦ radixCarryDensityWeight_pos (hS q hq).one_le k (e q))
        (fun q _ ↦ radixCarryDensityWeight_le_one q k (e q)) ⟨p, hp, hlt⟩
    rw [Finset.prod_const_one, hprod] at hprod_lt; exact lt_irrefl 1 hprod_lt
  · intro hall
    exact Finset.prod_eq_one fun p hp ↦
      (radixCarryDensityWeight_eq_one_iff (hS p hp).one_le k (e p)).mpr (hall p hp)

/-- Two-sided `ℝ≥0` density sandwich for `Nat.periodicResidueFilter M R a (a + N)`. -/
theorem periodicResidueDensity_sandwich {M : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, r < M) (hM : 0 < M) {N : ℕ} (hN : 0 < N) (a : ℕ) :
    (R.card : ℝ≥0) / (M : ℝ≥0) - (R.card : ℝ≥0) / (N : ℝ≥0) ≤
        ((Nat.periodicResidueFilter M R a (a + N)).card : ℝ≥0) / (N : ℝ≥0) ∧
      ((Nat.periodicResidueFilter M R a (a + N)).card : ℝ≥0) / (N : ℝ≥0) ≤
        (R.card : ℝ≥0) / (M : ℝ≥0) + (R.card : ℝ≥0) / (N : ℝ≥0) := by
  set C : ℕ := (Nat.periodicResidueFilter M R a (a + N)).card
  have hM' : (0 : ℝ≥0) < (M : ℝ≥0) := by exact_mod_cast hM
  have hN' : (0 : ℝ≥0) < (N : ℝ≥0) := by exact_mod_cast hN
  have hlo : (N / M) * R.card ≤ C := Nat.mul_card_le_card_periodicResidueFilter hR a N
  have hhi : C ≤ (N / M) * R.card + R.card := Nat.card_periodicResidueFilter_le_mul_add hR a N
  have hdiv_le : ((N / M : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) / (M : ℝ≥0) := by
    rw [le_div_iff₀ hM']; exact_mod_cast Nat.div_mul_le_self N M
  have hle_div_succ : (N : ℝ≥0) / (M : ℝ≥0) ≤ ((N / M : ℕ) : ℝ≥0) + 1 := by
    rw [div_le_iff₀ hM']
    have hnat : N ≤ (N / M + 1) * M := by have := Nat.lt_mul_div_succ N hM; nlinarith
    have hcast : (N : ℝ≥0) ≤ ((N / M + 1 : ℕ) : ℝ≥0) * (M : ℝ≥0) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_one] using hcast
  constructor
  · rw [tsub_le_iff_right, ← add_div, le_div_iff₀ hN']
    have hlo' : (((N / M * R.card : ℕ) : ℝ≥0)) ≤ (C : ℝ≥0) := by exact_mod_cast hlo
    calc
      ((R.card : ℝ≥0) / (M : ℝ≥0)) * (N : ℝ≥0)
        = ((N : ℝ≥0) / (M : ℝ≥0)) * (R.card : ℝ≥0) := by ring
      _ ≤ (((N / M : ℕ) : ℝ≥0) + 1) * (R.card : ℝ≥0) :=
          mul_le_mul_of_nonneg_right hle_div_succ zero_le
      _ = (((N / M * R.card : ℕ) : ℝ≥0)) + (R.card : ℝ≥0) := by
          rw [add_mul, one_mul, Nat.cast_mul]
      _ ≤ (C : ℝ≥0) + (R.card : ℝ≥0) := add_le_add hlo' le_rfl
  · have h2 : (C : ℝ≥0) ≤ (N : ℝ≥0) * ((R.card : ℝ≥0) / (M : ℝ≥0)) + (R.card : ℝ≥0) := by
      calc
        (C : ℝ≥0) ≤ ((N / M : ℕ) : ℝ≥0) * (R.card : ℝ≥0) + (R.card : ℝ≥0) := by
            have hc : (C : ℝ≥0) ≤ (((N / M * R.card + R.card : ℕ) : ℝ≥0)) := by exact_mod_cast hhi
            simpa only [Nat.cast_add, Nat.cast_mul] using hc
        _ ≤ ((N : ℝ≥0) / (M : ℝ≥0)) * (R.card : ℝ≥0) + (R.card : ℝ≥0) :=
            add_le_add (mul_le_mul_of_nonneg_right hdiv_le zero_le) le_rfl
        _ = (N : ℝ≥0) * ((R.card : ℝ≥0) / (M : ℝ≥0)) + (R.card : ℝ≥0) := by ring
    have h3 : (C : ℝ≥0) / (N : ℝ≥0) ≤
        ((N : ℝ≥0) * ((R.card : ℝ≥0) / (M : ℝ≥0)) + (R.card : ℝ≥0)) / (N : ℝ≥0) :=
      div_le_div_of_nonneg_right h2 zero_le
    rwa [add_div, mul_div_cancel_left₀ _ (ne_of_gt hN')] at h3

/-- Specialization of `periodicResidueDensity_sandwich` to interval densities of binomial
coefficients simultaneously indivisible by every prime in `S`. -/
theorem crtDigitDomDensity_interval_sandwich {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {e : ℕ → ℕ} {k a N : ℕ} (hka : k ≤ a) (he : ∀ p ∈ S, Nat.log p k + 1 ≤ e p)
    (hN : 0 < N) :
    crtDigitDomDensity S e k - ((∏ p ∈ S, p ^ e p : ℕ) : ℝ≥0) / (N : ℝ≥0) ≤
        (#((Finset.Ico a (a + N)).filter (fun n ↦ ∀ p ∈ S, ¬ p ∣ n.choose k)) : ℝ≥0) /
          (N : ℝ≥0) ∧
      (#((Finset.Ico a (a + N)).filter (fun n ↦ ∀ p ∈ S, ¬ p ∣ n.choose k)) : ℝ≥0) /
          (N : ℝ≥0) ≤
        crtDigitDomDensity S e k + ((∏ p ∈ S, p ^ e p : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
  set M : ℕ := ∏ p ∈ S, p ^ e p
  set R : Finset ℕ := Nat.crtDigitDominatingResidues S e k
  have hM : 0 < M := Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _
  have hR : ∀ r ∈ R, r < M := fun r hr ↦ (Nat.mem_crtDigitDominatingResidues.mp hr).1
  have hcard : R.card ≤ M := by
    have hsub : R ⊆ Finset.range M := fun r hr ↦ Finset.mem_range.mpr (hR r hr)
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have herr : (R.card : ℝ≥0) / (N : ℝ≥0) ≤ (M : ℝ≥0) / (N : ℝ≥0) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard) zero_le
  have hfilt := Nat.filter_forall_not_dvd_choose_eq_periodicResidueFilter hS hka he (b := a + N)
  have hs := periodicResidueDensity_sandwich hR hM hN a
  rw [← hfilt] at hs
  have hcrt : crtDigitDomDensity S e k = (R.card : ℝ≥0) / (M : ℝ≥0) := by
    unfold crtDigitDomDensity; rfl
  rw [hcrt]
  exact ⟨le_trans (tsub_le_tsub_left herr _) hs.1, le_trans hs.2 (add_le_add_right herr _)⟩

/-! ## Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Witness comparing base-5 carry-free digit dominance (`radixCarry 5 10 2 = 0`, norm `1`)
with base-3 carry (`radixCarry 3 10 2 = 1`, norm `3⁻¹`) for `n = 12, k = 10`, together with
Lucas's digit product congruence. -/
private theorem carryFree_digitDom_five_twelve_witness :
    Nat.IsDigitDominating 5 10 12 ∧
      ¬ Nat.IsDigitDominating 3 10 12 ∧
      Nat.radixCarry 5 10 2 = 0 ∧
      Nat.radixCarry 3 10 2 = 1 ∧
      pAdicBinomialNorm 5 12 10 = 1 ∧
      pAdicBinomialNorm 3 12 10 = (3 : ℝ≥0)⁻¹ ∧
      (∏ i ∈ Finset.range 2, (12 / 5 ^ i % 5).choose (10 / 5 ^ i % 5)) = 1 ∧
      (∏ i ∈ Finset.range 3, (12 / 3 ^ i % 3).choose (10 / 3 ^ i % 3)) = 0 := by
  have h5_dom : Nat.IsDigitDominating 5 10 12 := Nat.isDigitDominating_five_ten_twelve
  have h3_ndom : ¬ Nat.IsDigitDominating 3 10 12 := Nat.not_isDigitDominating_three_ten_twelve
  have h5_rc : Nat.radixCarry 5 10 2 = 0 :=
    (isDigitDominating_iff_radixCarry_zero (by decide) (by decide)).mp h5_dom
  have h12_10 : (12 : ℕ).choose 10 = 66 := by decide
  have h66 : (66 : ℕ) = 2 * (3 * 11) := rfl
  have h3_fact : (66 : ℕ).factorization 3 = 1 := by
    rw [h66, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.prime_two.factorization, Nat.prime_three.factorization,
      Nat.prime_eleven.factorization]
  have h3_rc : Nat.radixCarry 3 10 2 = 1 := by
    have h := Nat.factorization_choose_eq_radixCarry Nat.prime_three (n := 12) (k := 10) (by decide)
    rw [h12_10, h3_fact] at h
    exact h.symm
  have h5_norm : pAdicBinomialNorm 5 12 10 = 1 :=
    (pAdicBinomialNorm_eq_one_iff_isDigitDominating Nat.prime_five (by decide)).mpr h5_dom
  have h3_norm : pAdicBinomialNorm 3 12 10 = (3 : ℝ≥0)⁻¹ := by
    rw [pAdicBinomialNorm_eq_inv_pow_radixCarry Nat.prime_three (by decide)]
    have hsub : (12 - 10 : ℕ) = 2 := rfl
    rw [hsub, h3_rc, pow_one]
    norm_num
  have h5_prod : (∏ i ∈ Finset.range 2, (12 / 5 ^ i % 5).choose (10 / 5 ^ i % 5)) = 1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have h3_prod : (∏ i ∈ Finset.range 3, (12 / 3 ^ i % 3).choose (10 / 3 ^ i % 3)) = 0 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  exact ⟨h5_dom, h3_ndom, h5_rc, h3_rc, h5_norm, h3_norm, h5_prod, h3_prod⟩

/-- Witness verifying primes `p ∈ {2, 3, 5}` valuations (`factorization` and `padicValNat`) of
`12.choose 10 = 66` match both `Nat.radixCarry` and explicit `radixCarryAt` sums. -/
private theorem kummerCarrySum_chooseTwelveTen_witness :
    (12 : ℕ).choose 10 = 66 ∧
      padicValNat 2 ((12 : ℕ).choose 10) = 1 ∧
      Nat.radixCarry 2 10 2 = 1 ∧
      (∑ i ∈ Finset.range (Nat.log 2 12 + 1), radixCarryAt 2 10 2 i) = 1 ∧
      padicValNat 3 ((12 : ℕ).choose 10) = 1 ∧
      Nat.radixCarry 3 10 2 = 1 ∧
      (∑ i ∈ Finset.range (Nat.log 3 12 + 1), radixCarryAt 3 10 2 i) = 1 ∧
      padicValNat 5 ((12 : ℕ).choose 10) = 0 ∧
      Nat.radixCarry 5 10 2 = 0 ∧
      (∑ i ∈ Finset.range (Nat.log 5 12 + 1), radixCarryAt 5 10 2 i) = 0 := by
  have hc : (12 : ℕ).choose 10 = 66 := by decide
  have h66 : (66 : ℕ) = 2 * (3 * 11) := rfl
  have h66_fac : (66 : ℕ).factorization =
      Finsupp.single 2 1 + (Finsupp.single 3 1 + Finsupp.single 11 1) := by
    rw [h66, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide),
      Nat.prime_two.factorization, Nat.prime_three.factorization, Nat.prime_eleven.factorization]
  have hf2 : (66 : ℕ).factorization 2 = 1 := by simp [h66_fac]
  have hf3 : (66 : ℕ).factorization 3 = 1 := by simp [h66_fac]
  have hf5 : (66 : ℕ).factorization 5 = 0 := by simp [h66_fac]
  have hv2 : padicValNat 2 ((12 : ℕ).choose 10) = 1 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two, hc, hf2]
  have hv3 : padicValNat 3 ((12 : ℕ).choose 10) = 1 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_three, hc, hf3]
  have hv5 : padicValNat 5 ((12 : ℕ).choose 10) = 0 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_five, hc, hf5]
  have hsub : (12 - 10 : ℕ) = 2 := rfl
  have hr2 : Nat.radixCarry 2 10 2 = 1 := by
    rw [← hsub, ← padicValNat_choose_eq_radixCarry Nat.prime_two (by decide)]; exact hv2
  have hr3 : Nat.radixCarry 3 10 2 = 1 := by
    rw [← hsub, ← padicValNat_choose_eq_radixCarry Nat.prime_three (by decide)]; exact hv3
  have hr5 : Nat.radixCarry 5 10 2 = 0 := by
    rw [← hsub, ← padicValNat_choose_eq_radixCarry Nat.prime_five (by decide)]; exact hv5
  have hs2 : (∑ i ∈ Finset.range (Nat.log 2 12 + 1), radixCarryAt 2 10 2 i) = 1 := by
    rw [← hsub, ← padicValNat_choose_eq_carrySum Nat.prime_two (by decide)]; exact hv2
  have hs3 : (∑ i ∈ Finset.range (Nat.log 3 12 + 1), radixCarryAt 3 10 2 i) = 1 := by
    rw [← hsub, ← padicValNat_choose_eq_carrySum Nat.prime_three (by decide)]; exact hv3
  have hs5 : (∑ i ∈ Finset.range (Nat.log 5 12 + 1), radixCarryAt 5 10 2 i) = 0 := by
    rw [← hsub, ← padicValNat_choose_eq_carrySum Nat.prime_five (by decide)]; exact hv5
  exact ⟨hc, hv2, hr2, hs2, hv3, hr3, hs3, hv5, hr5, hs5⟩

/-- Witness computing explicit `ℝ≥0` values of `radixCarryDensityWeight`, `crtDigitDomDensity`,
and the base-2 Glaisher digit-dominance count. -/
private theorem digitDomDensity_nnreal_witness :
    radixCarryDensityWeight 2 1 2 = (1 : ℝ≥0) / 2 ∧
      radixCarryDensityWeight 3 1 1 = (2 : ℝ≥0) / 3 ∧
      crtDigitDomDensity {2, 3} (fun p ↦ if p = 2 then 2 else 1) 1 = (1 : ℝ≥0) / 3 ∧
      #{k ∈ Finset.range (2 ^ 3) | Nat.IsDigitDominating 2 k 5} = 4 := by
  have hw2 : radixCarryDensityWeight 2 1 2 = (1 : ℝ≥0) / 2 := by
    rw [radixCarryDensityWeight_eq_prod (by decide) 1 2, Finset.prod_range_succ,
      Finset.prod_range_one]; norm_num
  have hw3 : radixCarryDensityWeight 3 1 1 = (2 : ℝ≥0) / 3 := by
    rw [radixCarryDensityWeight_eq_prod (by decide) 1 1, Finset.prod_range_one]; norm_num
  have hS : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> [exact Nat.prime_two; exact Nat.prime_three]
  have hcrt :
      crtDigitDomDensity {2, 3} (fun p ↦ if p = 2 then 2 else 1) 1 = (1 : ℝ≥0) / 3 := by
    rw [crtDigitDomDensity_eq_prod hS, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    simp only [↓reduceIte, (by decide : ¬ (3 : ℕ) = 2)]; rw [hw2, hw3]; norm_num
  have hglaisher : #{k ∈ Finset.range (2 ^ 3) | Nat.IsDigitDominating 2 k 5} = 4 := by
    rw [glaisher_count_isDigitDominating Nat.prime_two,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  exact ⟨hw2, hw3, hcrt, hglaisher⟩

end PaperLib.Data.NNReal
