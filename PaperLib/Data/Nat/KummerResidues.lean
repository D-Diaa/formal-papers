module

public import PaperLib.Data.Nat.RadixCarry

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Kummer's Digit-Dominance Criterion, CRT Residue Counts, and Periodic Interval Filters

This module builds on `PaperLib.Data.Nat.RadixCarry` to develop the positional digit-dominance
order in an arbitrary radix `b`, derive Kummer's digit-dominance criterion and prime-power
periodicity for prime non-divisibility of binomial coefficients, compute exact cardinalities of
digit-dominating residue classes modulo `b ^ T` and modulo squarefree-supported prime-power
products via the Chinese Remainder Theorem, and establish exact and division-algorithm counting
bounds for periodic residue filters on natural-number intervals.

## Main declarations

* `Nat.IsDigitDominating`, `Nat.IsDigitDominatingUpTo`: pointwise base-`b` digit dominance (over all
  positions or below a cutoff `T`), with reflexivity, transitivity, antisymmetry for `2 ≤ b`,
  cutoff equivalence for `k < b ^ T`, modulo-`b ^ T` periodicity, and positive/negative witnesses.
* `Nat.isCarryFree_sub_iff_isDigitDominating`: for `2 ≤ b` and `k ≤ n`, carry-free addition of
  `(k, n - k)` in base `b` is equivalent to base-`b` digit dominance of `k` by `n`.
* `Nat.Prime.not_dvd_choose_iff_isDigitDominating`,
  `Nat.Prime.not_dvd_choose_iff_isDigitDominatingUpTo`,
  `Nat.Prime.not_dvd_choose_iff_mod_pow`, `Nat.Prime.not_dvd_choose_iff_of_modEq`,
  `Nat.Prime.not_dvd_choose_of_mod_pow_eq`: Kummer's digit-dominance criterion and prime-power
  periodicity for `¬ p ∣ n.choose k`.
* `Nat.digitDominatingResidues`, `Nat.digitDominatingResidues_succ`,
  `Nat.card_digitDominatingResidues`: finset of residues in `Finset.range (b ^ T)` dominating `k`
  on the first `T` base-`b` digits, with exact cardinality `∏ i ∈ range T, (b - k / b ^ i % b)`.
* `Nat.crtDigitDominatingResidues`, `Nat.card_crtDigitDominatingResidues`,
  `Nat.forall_not_dvd_choose_iff_mod_mem_crtDigitDominatingResidues`: simultaneous digit-dominating
  residues modulo `∏ p ∈ S, p ^ e p` and their exact CRT product cardinality for finite prime sets.
* `Nat.periodicResidueFilter`, `Nat.card_periodicResidueFilter_period`,
  `Nat.card_periodicResidueFilter_mul_period`, `Nat.card_periodicResidueFilter_add_eq`,
  `Nat.mul_card_le_card_periodicResidueFilter`, `Nat.card_periodicResidueFilter_le_succ_mul`,
  `Nat.card_periodicResidueFilter_le_mul_add`,
  `Nat.filter_forall_not_dvd_choose_eq_periodicResidueFilter`: periodic residue counting on
  half-open intervals `[a, b)` and exact division-algorithm bounds.
-/

@[expose] public section

namespace Nat

open Finset

/-! ### Base-`b` Digit Dominance -/

/-- Pointwise base-`b` digit dominance: every base-`b` digit of `k` is at most the corresponding
base-`b` digit of `n`. -/
def IsDigitDominating (b k n : ℕ) : Prop :=
  ∀ i : ℕ, k / b ^ i % b ≤ n / b ^ i % b

/-- Definitional expansion of `Nat.IsDigitDominating`. -/
theorem isDigitDominating_def (b k n : ℕ) :
    IsDigitDominating b k n = (∀ i : ℕ, k / b ^ i % b ≤ n / b ^ i % b) := by
  rfl

/-- Logical equivalence characterizing `Nat.IsDigitDominating`. -/
@[simp, grind =]
theorem isDigitDominating_iff {b k n : ℕ} :
    IsDigitDominating b k n ↔ ∀ i : ℕ, k / b ^ i % b ≤ n / b ^ i % b := by
  rfl

/-- Truncated base-`b` digit dominance: the first `T` base-`b` digits of `k` (at positions `i < T`)
are each at most the corresponding digit of `n`. -/
def IsDigitDominatingUpTo (b k n T : ℕ) : Prop :=
  ∀ i < T, k / b ^ i % b ≤ n / b ^ i % b

/-- Definitional expansion of `Nat.IsDigitDominatingUpTo`. -/
theorem isDigitDominatingUpTo_def (b k n T : ℕ) :
    IsDigitDominatingUpTo b k n T = (∀ i < T, k / b ^ i % b ≤ n / b ^ i % b) := by
  rfl

/-- Logical equivalence characterizing `Nat.IsDigitDominatingUpTo`. -/
@[simp, grind =]
theorem isDigitDominatingUpTo_iff {b k n T : ℕ} :
    IsDigitDominatingUpTo b k n T ↔ ∀ i < T, k / b ^ i % b ≤ n / b ^ i % b := by
  rfl

/-- Decidability of truncated base-`b` digit dominance `Nat.IsDigitDominatingUpTo`. -/
instance instDecidableIsDigitDominatingUpTo (b k n T : ℕ) :
    Decidable (IsDigitDominatingUpTo b k n T) :=
  inferInstanceAs (Decidable (∀ i < T, k / b ^ i % b ≤ n / b ^ i % b))

private lemma mod_pow_eq_sum_digits_slice (b x T : ℕ) :
    x % b ^ T = ∑ i ∈ range T, (x / b ^ i % b) * b ^ i := by
  induction T with
  | zero => simp [Nat.mod_one]
  | succ T ih =>
    rw [sum_range_succ, ← ih]
    have h1 : x % b ^ (T + 1) = x % b ^ T + b ^ T * (x % b ^ (T + 1) / b ^ T) := by
      conv_lhs => rw [← mod_add_div (x % b ^ (T + 1)) (b ^ T)]
      rw [mod_mod_of_dvd x (pow_dvd_pow b (Nat.le_succ T))]
    have h2 : x % b ^ (T + 1) / b ^ T = x / b ^ T % b := by
      rw [pow_succ, mod_mul_right_div_self]
    rw [h1, h2, Nat.mul_comm (b ^ T)]

private lemma div_pow_mod_of_mod_pow {b n i T : ℕ} (hi : i < T) :
    (n % b ^ T) / b ^ i % b = n / b ^ i % b := by
  have hdvd : b ^ (i + 1) ∣ b ^ T := pow_dvd_pow b hi
  rw [← mod_mul_right_div_self, ← pow_succ, mod_mod_of_dvd n hdvd, pow_succ, mod_mul_right_div_self]

/-- Base-`b` digit dominance is reflexive. -/
theorem IsDigitDominating.refl (b n : ℕ) : IsDigitDominating b n n :=
  fun _ ↦ le_rfl

/-- Base-`b` digit dominance is transitive. -/
theorem IsDigitDominating.trans {b k m n : ℕ} (h₁ : IsDigitDominating b k m)
    (h₂ : IsDigitDominating b m n) : IsDigitDominating b k n :=
  fun i ↦ (h₁ i).trans (h₂ i)

/-- Every natural number digit-dominates `0` in every base `b`. -/
theorem isDigitDominating_zero_left (b n : ℕ) : IsDigitDominating b 0 n := by
  intro i
  simp

/-- Truncated base-`b` digit dominance is reflexive. -/
theorem IsDigitDominatingUpTo.refl (b n T : ℕ) : IsDigitDominatingUpTo b n n T :=
  fun _ _ ↦ le_rfl

/-- Truncated base-`b` digit dominance is transitive. -/
theorem IsDigitDominatingUpTo.trans {b k m n T : ℕ} (h₁ : IsDigitDominatingUpTo b k m T)
    (h₂ : IsDigitDominatingUpTo b m n T) : IsDigitDominatingUpTo b k n T :=
  fun i hi ↦ (h₁ i hi).trans (h₂ i hi)

/-- Truncated base-`b` digit dominance is antitone in the cutoff `T`. -/
theorem IsDigitDominatingUpTo.mono {b k n T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (h : IsDigitDominatingUpTo b k n T₂) : IsDigitDominatingUpTo b k n T₁ :=
  fun i hi ↦ h i (hi.trans_le hT)

/-- Truncated base-`b` digit dominance up to `T` implies the natural-number order on remainders
modulo `b ^ T`. -/
theorem IsDigitDominatingUpTo.mod_le {b k n T : ℕ} (h : IsDigitDominatingUpTo b k n T) :
    k % b ^ T ≤ n % b ^ T := by
  rw [mod_pow_eq_sum_digits_slice b k T, mod_pow_eq_sum_digits_slice b n T]
  exact sum_le_sum fun i hi ↦ Nat.mul_le_mul_right (b ^ i) (h i (mem_range.mp hi))

/-- For `2 ≤ b`, base-`b` digit dominance implies `k ≤ n`. -/
theorem IsDigitDominating.le {b k n : ℕ} (hb : 2 ≤ b) (h : IsDigitDominating b k n) : k ≤ n := by
  set T := Nat.log b (max k n) + 1
  have hmax : max k n < b ^ T := lt_pow_succ_log_self (by omega) (max k n)
  have hk : k < b ^ T := (le_max_left k n).trans_lt hmax
  have hn : n < b ^ T := (le_max_right k n).trans_lt hmax
  have hmod : k % b ^ T ≤ n % b ^ T :=
    IsDigitDominatingUpTo.mod_le (fun i _ ↦ h i)
  rwa [mod_eq_of_lt hk, mod_eq_of_lt hn] at hmod

/-- For `2 ≤ b`, base-`b` digit dominance is antisymmetric. -/
theorem IsDigitDominating.antisymm {b k n : ℕ} (hb : 2 ≤ b) (h₁ : IsDigitDominating b k n)
    (h₂ : IsDigitDominating b n k) : k = n :=
  le_antisymm (h₁.le hb) (h₂.le hb)

/-- For `2 ≤ b`, only `0` is base-`b` digit-dominated by `0`. -/
theorem isDigitDominating_zero_right_iff {b k : ℕ} (hb : 2 ≤ b) :
    IsDigitDominating b k 0 ↔ k = 0 :=
  ⟨fun h ↦ Nat.eq_zero_of_le_zero (h.le hb), fun h ↦ h ▸ IsDigitDominating.refl b 0⟩

/-- Cutoff equivalence: whenever `k < b ^ T`, full base-`b` digit dominance is equivalent to
truncated digit dominance on positions `i < T`. -/
theorem isDigitDominating_iff_isDigitDominatingUpTo {b k n T : ℕ} (hk : k < b ^ T) :
    IsDigitDominating b k n ↔ IsDigitDominatingUpTo b k n T := by
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i < T
  · exact h i hi
  · rcases eq_or_ne b 0 with rfl | hb0
    · rcases T with _ | T
      · simp only [pow_zero, Nat.lt_one_iff] at hk
        simp [hk]
      · simp at hk
    · have hle : b ^ T ≤ b ^ i := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb0) (not_lt.mp hi)
      rw [div_eq_of_lt (hk.trans_le hle), zero_mod]
      exact Nat.zero_le _

/-- Truncated base-`b` digit dominance up to `0` holds vacuously. -/
theorem isDigitDominatingUpTo_zero (b k n : ℕ) : IsDigitDominatingUpTo b k n 0 :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Step characterization of truncated digit dominance at `T + 1`. -/
theorem isDigitDominatingUpTo_succ_iff {b k n T : ℕ} :
    IsDigitDominatingUpTo b k n (T + 1) ↔
      IsDigitDominatingUpTo b k n T ∧ k / b ^ T % b ≤ n / b ^ T % b := by
  simp only [isDigitDominatingUpTo_iff]
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h T (Nat.lt_succ_self T)⟩
  · rintro ⟨hT, hlast⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hT i hlt
    · exact hlast

/-- Modulo-`b ^ T` periodicity of truncated base-`b` digit dominance in the upper argument. -/
theorem isDigitDominatingUpTo_mod_pow_iff (b k n T : ℕ) :
    IsDigitDominatingUpTo b k (n % b ^ T) T ↔ IsDigitDominatingUpTo b k n T := by
  simp only [isDigitDominatingUpTo_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [div_pow_mod_of_mod_pow hi]

/-- Modulo-`b ^ T` periodicity of truncated base-`b` digit dominance in the lower argument. -/
theorem isDigitDominatingUpTo_mod_pow_left_iff (b k n T : ℕ) :
    IsDigitDominatingUpTo b (k % b ^ T) n T ↔ IsDigitDominatingUpTo b k n T := by
  simp only [isDigitDominatingUpTo_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [div_pow_mod_of_mod_pow hi]

/-- Congruence invariance of truncated base-`b` digit dominance modulo `b ^ T`. -/
theorem isDigitDominatingUpTo_congr_right {b k m n T : ℕ} (h : m ≡ n [MOD b ^ T]) :
    IsDigitDominatingUpTo b k m T ↔ IsDigitDominatingUpTo b k n T := by
  rw [← isDigitDominatingUpTo_mod_pow_iff b k m T, ← isDigitDominatingUpTo_mod_pow_iff b k n T,
    show m % b ^ T = n % b ^ T from h]

/-- Positive witness: `12` digit-dominates `10` in base `5` (`(2, 0)_5 ≤ (2, 2)_5`). -/
theorem isDigitDominating_five_ten_twelve : IsDigitDominating 5 10 12 := by
  rw [isDigitDominating_iff_isDigitDominatingUpTo (T := 2) (by decide)]
  decide

/-- Negative witness: `12` does not digit-dominate `10` in base `3` (`(1, 0, 1)_3` vs `(1, 1, 0)_3`
at position `0`). -/
theorem not_isDigitDominating_three_ten_twelve : ¬ IsDigitDominating 3 10 12 := by
  intro h
  have h0 := h 0
  omega

/-- Non-vacuity witness for `Nat.IsDigitDominating` on nontrivial positive parameters. -/
theorem exists_pos_isDigitDominating :
    ∃ b k n : ℕ, 2 ≤ b ∧ 0 < k ∧ k < n ∧ IsDigitDominating b k n :=
  ⟨5, 10, 12, by decide, by decide, by decide, isDigitDominating_five_ten_twelve⟩

/-- Non-tautology witness for `Nat.IsDigitDominating` on nontrivial positive parameters. -/
theorem exists_pos_not_isDigitDominating :
    ∃ b k n : ℕ, 2 ≤ b ∧ 0 < k ∧ k < n ∧ ¬ IsDigitDominating b k n :=
  ⟨3, 10, 12, by decide, by decide, by decide, not_isDigitDominating_three_ten_twelve⟩

/-! ### Kummer's Digit-Dominance Criterion and Prime-Power Periodicity -/

private lemma sum_digits_lt_pow {b : ℕ} (f : ℕ → ℕ) (hf : ∀ j, f j < b) (T : ℕ) :
    ∑ j ∈ range T, f j * b ^ j < b ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, pow_succ']
    calc
      (∑ j ∈ range T, f j * b ^ j) + f T * b ^ T
          < b ^ T + f T * b ^ T := Nat.add_lt_add_right ih _
      _ = (f T + 1) * b ^ T := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ b * b ^ T := Nat.mul_le_mul_right _ (hf T)

private lemma sum_digits_div_pow_mod {b : ℕ} (hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ j, f j < b) :
    ∀ T i, i < T → (∑ j ∈ range T, f j * b ^ j) / b ^ i % b = f i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | T + 1, i, hi => by
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · obtain ⟨c, hc⟩ := pow_dvd_pow b hlt
      have hmod :
          ((∑ j ∈ range T, f j * b ^ j) + f T * b ^ T) % b ^ (i + 1) =
            (∑ j ∈ range T, f j * b ^ j) % b ^ (i + 1) := by
        rw [hc, ← Nat.mul_assoc, Nat.mul_comm (f T), Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [← mod_mul_right_div_self, ← pow_succ, hmod, pow_succ, mod_mul_right_div_self]
      exact sum_digits_div_pow_mod hb f hf T i hlt
    · rw [Nat.add_mul_div_right _ _ (pow_pos hb i), div_eq_of_lt (sum_digits_lt_pow f hf i),
        Nat.zero_add, mod_eq_of_lt (hf i)]

private lemma add_mod_pow_lt_of_forall_digit_add_lt {b k m : ℕ}
    (hdig : ∀ i : ℕ, k / b ^ i % b + m / b ^ i % b < b) (i : ℕ) :
    k % b ^ i + m % b ^ i < b ^ i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hslice (x : ℕ) : x % b ^ (i + 1) = x % b ^ i + (x / b ^ i % b) * b ^ i := by
      rw [mod_pow_eq_sum_digits_slice b x (i + 1), sum_range_succ,
        ← mod_pow_eq_sum_digits_slice b x i]
    rw [hslice k, hslice m, pow_succ']
    calc
      k % b ^ i + k / b ^ i % b * b ^ i + (m % b ^ i + m / b ^ i % b * b ^ i)
          = (k % b ^ i + m % b ^ i) + (k / b ^ i % b + m / b ^ i % b) * b ^ i := by
            rw [Nat.add_mul]
            omega
      _ < b ^ i + (k / b ^ i % b + m / b ^ i % b) * b ^ i := Nat.add_lt_add_right ih _
      _ = (k / b ^ i % b + m / b ^ i % b + 1) * b ^ i := by
            rw [Nat.add_mul (k / b ^ i % b + m / b ^ i % b) 1, Nat.one_mul, Nat.add_comm]
      _ ≤ b * b ^ i := Nat.mul_le_mul_right _ (hdig i)

/-- For every radix `2 ≤ b` and `k ≤ n`, carry-free addition of `(k, n - k)` in base `b` is
equivalent to base-`b` digit dominance of `k` by `n`. -/
theorem isCarryFree_sub_iff_isDigitDominating {b n k : ℕ} (hb : 2 ≤ b) (hkn : k ≤ n) :
    IsCarryFree b k (n - k) ↔ IsDigitDominating b k n := by
  rw [isCarryFree_iff_forall_digit_add_lt hb, isDigitDominating_iff]
  set m := n - k
  have hkm : k + m = n := Nat.add_sub_of_le hkn
  constructor
  · intro hdig i
    have hcarry := add_mod_pow_lt_of_forall_digit_add_lt hdig i
    have hdiv : n / b ^ i = k / b ^ i + m / b ^ i := by
      rw [← hkm, Nat.add_div (pow_pos (by omega) i),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcarry), Nat.add_zero]
    rw [hdiv, Nat.add_mod, mod_eq_of_lt (hdig i)]
    exact Nat.le_add_right _ _
  · intro hdom
    set T := Nat.log b n + 1
    have hnT : n < b ^ T := lt_pow_succ_log_self (by omega) n
    have hkT : k < b ^ T := hkn.trans_lt hnT
    have hmT : m < b ^ T := (Nat.sub_le n k).trans_lt hnT
    let d : ℕ → ℕ := fun j ↦ n / b ^ j % b - k / b ^ j % b
    have hd : ∀ j, d j < b := fun j ↦ (Nat.sub_le _ _).trans_lt (mod_lt _ (by omega))
    have hm_eq : m = ∑ j ∈ range T, d j * b ^ j := by
      have hadd : k + ∑ j ∈ range T, d j * b ^ j = n := by
        rw [← mod_eq_of_lt hkT, ← mod_eq_of_lt hnT, mod_pow_eq_sum_digits_slice b k T,
          mod_pow_eq_sum_digits_slice b n T, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← Nat.add_mul, Nat.add_sub_of_le (hdom j)]
      omega
    intro i
    by_cases hi : i < T
    · have hmi : m / b ^ i % b = d i := by
        rw [hm_eq]
        exact sum_digits_div_pow_mod (by omega) d hd T i hi
      rw [hmi, Nat.add_sub_of_le (hdom i)]
      exact mod_lt _ (by omega)
    · have hpow : b ^ T ≤ b ^ i := Nat.pow_le_pow_right (by omega) (not_lt.mp hi)
      rw [div_eq_of_lt (hkT.trans_le hpow), div_eq_of_lt (hmT.trans_le hpow)]
      simp only [zero_mod, Nat.add_zero]
      omega

/-- **Kummer's digit-dominance criterion:** for prime `p` and `k ≤ n`, `p` does not divide
`n.choose k` if and only if every base-`p` digit of `k` is at most the corresponding base-`p` digit
of `n`. -/
theorem Prime.not_dvd_choose_iff_isDigitDominating {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    ¬ p ∣ n.choose k ↔ IsDigitDominating p k n :=
  (hp.not_dvd_choose_iff_isCarryFree hkn).trans
    (isCarryFree_sub_iff_isDigitDominating hp.two_le hkn)

/-- Finite-cutoff form of Kummer's digit-dominance criterion: for prime `p`, `k ≤ n`, and
`Nat.log p n ≤ t`, `p ∤ n.choose k` holds if and only if `k / p ^ i % p ≤ n / p ^ i % p` for all
`i ≤ t`. -/
theorem Prime.not_dvd_choose_iff_isDigitDominatingUpTo {p n k t : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (ht : Nat.log p n ≤ t) :
    ¬ p ∣ n.choose k ↔ ∀ i ≤ t, k / p ^ i % p ≤ n / p ^ i % p := by
  have hk : k < p ^ (t + 1) :=
    (hkn.trans_lt (lt_pow_succ_log_self hp.one_lt n)).trans_le
      (Nat.pow_le_pow_right hp.pos (Nat.add_le_add_right ht 1))
  rw [hp.not_dvd_choose_iff_isDigitDominating hkn, isDigitDominating_iff_isDigitDominatingUpTo hk,
    isDigitDominatingUpTo_iff]
  simp only [Nat.lt_succ_iff]

/-- Prime-power reduction of Kummer's criterion: for prime `p` and `k ≤ n`, `p ∤ n.choose k` depends
only on `n % p ^ (Nat.log p k + 1)` via truncated base-`p` digit dominance. -/
theorem Prime.not_dvd_choose_iff_mod_pow {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    ¬ p ∣ n.choose k ↔
      IsDigitDominatingUpTo p k (n % p ^ (Nat.log p k + 1)) (Nat.log p k + 1) := by
  have hk : k < p ^ (Nat.log p k + 1) := lt_pow_succ_log_self hp.one_lt k
  rw [hp.not_dvd_choose_iff_isDigitDominating hkn, isDigitDominating_iff_isDigitDominatingUpTo hk,
    isDigitDominatingUpTo_mod_pow_iff]

/-- Prime-power periodicity of `¬ p ∣ n.choose k`: if `k ≤ m`, `k ≤ n`, and
`m ≡ n [MOD p ^ (Nat.log p k + 1)]`, then `p ∤ m.choose k ↔ p ∤ n.choose k`. -/
theorem Prime.not_dvd_choose_iff_of_modEq {p m n k : ℕ} (hp : p.Prime) (hkm : k ≤ m)
    (hkn : k ≤ n) (hmn : m ≡ n [MOD p ^ (Nat.log p k + 1)]) :
    ¬ p ∣ m.choose k ↔ ¬ p ∣ n.choose k := by
  rw [hp.not_dvd_choose_iff_mod_pow hkm, hp.not_dvd_choose_iff_mod_pow hkn,
    show m % p ^ (Nat.log p k + 1) = n % p ^ (Nat.log p k + 1) from hmn]

/-- If `n % p ^ (Nat.log p k + 1) = k` for a prime `p`, then `p` does not divide `n.choose k`. -/
theorem Prime.not_dvd_choose_of_mod_pow_eq {p n k : ℕ} (hp : p.Prime)
    (h : n % p ^ (Nat.log p k + 1) = k) : ¬ p ∣ n.choose k := by
  have hkn : k ≤ n := h ▸ mod_le n _
  rw [hp.not_dvd_choose_iff_mod_pow hkn, h]
  exact IsDigitDominatingUpTo.refl p k (Nat.log p k + 1)

/-! ### Digit-Dominating Residue Finsets Modulo `b ^ T` -/

/-- The finset of residues `r < b ^ T` whose first `T` base-`b` digits dominate those of `k`. -/
def digitDominatingResidues (b k T : ℕ) : Finset ℕ :=
  (range (b ^ T)).filter (fun r ↦ IsDigitDominatingUpTo b k r T)

/-- Definitional expansion of `Nat.digitDominatingResidues`. -/
theorem digitDominatingResidues_def (b k T : ℕ) :
    digitDominatingResidues b k T =
      (range (b ^ T)).filter (fun r ↦ IsDigitDominatingUpTo b k r T) :=
  rfl

/-- Membership characterization for `Nat.digitDominatingResidues`. -/
@[simp, grind =]
theorem mem_digitDominatingResidues {b k T r : ℕ} :
    r ∈ digitDominatingResidues b k T ↔ r < b ^ T ∧ IsDigitDominatingUpTo b k r T := by
  simp [digitDominatingResidues_def]

/-- At width `T = 0`, the unique digit-dominating residue modulo `b ^ 0 = 1` is `0`. -/
theorem digitDominatingResidues_zero (b k : ℕ) :
    digitDominatingResidues b k 0 = {0} := by
  ext r
  simp only [mem_digitDominatingResidues, pow_zero, Nat.lt_one_iff, mem_singleton,
    and_iff_left_iff_imp]
  intro _
  exact isDigitDominatingUpTo_zero b k r

/-- Recursive product-image decomposition of `Nat.digitDominatingResidues` at `T + 1`: each residue
modulo `b ^ (T + 1)` splits uniquely into a residue modulo `b ^ T` and a top base-`b` digit in
`[k / b ^ T % b, b)`. -/
theorem digitDominatingResidues_succ (b k T : ℕ) :
    digitDominatingResidues b k (T + 1) =
      (digitDominatingResidues b k T ×ˢ Ico (k / b ^ T % b) b).image
        (fun p ↦ p.1 + p.2 * b ^ T) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · ext r
    simp [digitDominatingResidues_def]
  have hb : 0 < b := Nat.pos_of_ne_zero hb0
  have hpow : 0 < b ^ T := pow_pos hb T
  ext r
  simp only [mem_digitDominatingResidues, mem_image, mem_product, mem_Ico, Prod.exists]
  constructor
  · rintro ⟨hr, hdom⟩
    have hdivlt : r / b ^ T < b := by
      rw [pow_succ] at hr
      exact Nat.div_lt_of_lt_mul hr
    refine ⟨r % b ^ T, r / b ^ T, ⟨⟨mod_lt r hpow, ?_⟩, ?_, hdivlt⟩, ?_⟩
    · exact (isDigitDominatingUpTo_mod_pow_iff b k r T).mpr
        (isDigitDominatingUpTo_succ_iff.mp hdom).1
    · rw [← mod_eq_of_lt hdivlt]
      exact (isDigitDominatingUpTo_succ_iff.mp hdom).2
    · rw [Nat.mul_comm, mod_add_div]
  · rintro ⟨r', d, ⟨⟨hr', hdom'⟩, hkd, hdb⟩, rfl⟩
    have hlt : r' + d * b ^ T < b ^ (T + 1) := by
      rw [pow_succ']
      calc
        r' + d * b ^ T < b ^ T + d * b ^ T := Nat.add_lt_add_right hr' _
        _ = (d + 1) * b ^ T := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ b * b ^ T := Nat.mul_le_mul_right _ hdb
    refine ⟨hlt, isDigitDominatingUpTo_succ_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← isDigitDominatingUpTo_mod_pow_iff b k (r' + d * b ^ T) T,
        Nat.add_mul_mod_self_right, mod_eq_of_lt hr']
      exact hdom'
    · rw [Nat.add_mul_div_right _ _ hpow, div_eq_of_lt hr', Nat.zero_add, mod_eq_of_lt hdb]
      exact hkd

/-- Exact cardinality of `Nat.digitDominatingResidues` for every base `1 ≤ b`. -/
theorem card_digitDominatingResidues {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    (digitDominatingResidues b k T).card = ∏ i ∈ range T, (b - k / b ^ i % b) := by
  induction T with
  | zero =>
    rw [digitDominatingResidues_zero, card_singleton, prod_range_zero]
  | succ T ih =>
    have hpow : 0 < b ^ T := pow_pos hb T
    rw [digitDominatingResidues_succ, card_image_of_injOn, card_product, ih, Nat.card_Ico,
      prod_range_succ]
    rintro ⟨r₁, d₁⟩ h₁ ⟨r₂, d₂⟩ h₂ heq
    simp only [mem_coe, mem_product, mem_digitDominatingResidues, mem_Ico] at h₁ h₂
    have hmod : r₁ = r₂ := by
      have := congrArg (· % b ^ T) heq
      simpa [Nat.add_mul_mod_self_right, mod_eq_of_lt h₁.1.1, mod_eq_of_lt h₂.1.1] using this
    have hdiv : d₁ = d₂ := by
      have := congrArg (· / b ^ T) heq
      simpa [Nat.add_mul_div_right _ _ hpow, div_eq_of_lt h₁.1.1, div_eq_of_lt h₂.1.1] using this
    exact Prod.ext hmod hdiv

/-- For `1 ≤ b`, the digit-dominating residue finset modulo `b ^ T` has positive cardinality. -/
theorem card_digitDominatingResidues_pos {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    0 < (digitDominatingResidues b k T).card := by
  rw [card_digitDominatingResidues hb]
  exact prod_pos fun i _ ↦ Nat.sub_pos_of_lt (mod_lt _ hb)

/-- For `1 ≤ b`, `k % b ^ T` always belongs to `Nat.digitDominatingResidues b k T`. -/
theorem mod_pow_mem_digitDominatingResidues {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    k % b ^ T ∈ digitDominatingResidues b k T :=
  mem_digitDominatingResidues.mpr
    ⟨mod_lt k (pow_pos hb T),
      (isDigitDominatingUpTo_mod_pow_iff b k k T).mpr (IsDigitDominatingUpTo.refl b k T)⟩

private lemma pow_sub_one_div_pow_mod {b i T : ℕ} (hb : 1 ≤ b) (hi : i < T) :
    (b ^ T - 1) / b ^ i % b = b - 1 := by
  have hpi : 0 < b ^ i := pow_pos hb i
  have hpti : 0 < b ^ (T - i) := pow_pos hb (T - i)
  have hsplit : b ^ T - 1 = (b ^ i - 1) + (b ^ (T - i) - 1) * b ^ i := by
    have hmul : b ^ (T - i) * b ^ i = b ^ T := by
      rw [← pow_add, Nat.sub_add_cancel hi.le]
    have h1 : b ^ i ≤ b ^ T := Nat.pow_le_pow_right hb hi.le
    rw [Nat.sub_mul, Nat.one_mul, hmul]
    omega
  rw [hsplit, Nat.add_mul_div_right _ _ hpi, div_eq_of_lt (Nat.sub_lt hpi Nat.one_pos),
    Nat.zero_add]
  have hpt1 : 0 < b ^ (T - i - 1) := pow_pos hb (T - i - 1)
  have hpow_sub : b ^ (T - i) = b ^ (T - i - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hsplit2 : b ^ (T - i) - 1 = (b - 1) + (b ^ (T - i - 1) - 1) * b := by
    rw [Nat.sub_mul, Nat.one_mul, ← hpow_sub]
    have hle : b ≤ b ^ (T - i) := by
      rw [hpow_sub]
      exact Nat.le_mul_of_pos_left b hpt1
    omega
  rw [hsplit2, Nat.add_mul_mod_self_right, mod_eq_of_lt (Nat.sub_lt hb Nat.one_pos)]

/-- For `1 ≤ b`, the maximal residue `b ^ T - 1` belongs to `Nat.digitDominatingResidues b k T`. -/
theorem pow_sub_one_mem_digitDominatingResidues {b : ℕ} (hb : 1 ≤ b) (k T : ℕ) :
    b ^ T - 1 ∈ digitDominatingResidues b k T := by
  refine mem_digitDominatingResidues.mpr ⟨Nat.sub_lt (pow_pos hb T) Nat.one_pos, fun i hi ↦ ?_⟩
  rw [pow_sub_one_div_pow_mod hb hi]
  exact Nat.le_sub_one_of_lt (mod_lt _ hb)

/-- Whenever `k < b ^ T`, every residue in `Nat.digitDominatingResidues b k T` is at least `k`. -/
theorem le_of_mem_digitDominatingResidues {b k T r : ℕ} (hk : k < b ^ T)
    (hr : r ∈ digitDominatingResidues b k T) : k ≤ r := by
  obtain ⟨hrlt, hdom⟩ := mem_digitDominatingResidues.mp hr
  have hmod := hdom.mod_le
  rwa [mod_eq_of_lt hk, mod_eq_of_lt hrlt] at hmod

/-! ### CRT Simultaneous Digit-Dominating Residues -/

/-- The finset of residues modulo `∏ p ∈ S, p ^ e p` that simultaneously digit-dominate `k` in
base `p` on the first `e p` positions for every `p ∈ S`. -/
def crtDigitDominatingResidues (S : Finset ℕ) (e : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (range (∏ p ∈ S, p ^ e p)).filter (fun r ↦ ∀ p ∈ S, IsDigitDominatingUpTo p k r (e p))

/-- Definitional expansion of `Nat.crtDigitDominatingResidues`. -/
theorem crtDigitDominatingResidues_def (S : Finset ℕ) (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDominatingResidues S e k =
      (range (∏ p ∈ S, p ^ e p)).filter (fun r ↦ ∀ p ∈ S, IsDigitDominatingUpTo p k r (e p)) :=
  rfl

/-- Membership characterization for `Nat.crtDigitDominatingResidues`. -/
@[simp, grind =]
theorem mem_crtDigitDominatingResidues {S : Finset ℕ} {e : ℕ → ℕ} {k r : ℕ} :
    r ∈ crtDigitDominatingResidues S e k ↔
      r < ∏ p ∈ S, p ^ e p ∧ ∀ p ∈ S, IsDigitDominatingUpTo p k r (e p) := by
  simp [crtDigitDominatingResidues_def]

/-- For the empty modulus set, the unique simultaneous residue modulo `1` is `0`. -/
theorem crtDigitDominatingResidues_empty (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDominatingResidues ∅ e k = {0} := by
  ext r
  simp

/-- For a singleton modulus `{p}`, `Nat.crtDigitDominatingResidues` specializes to
`Nat.digitDominatingResidues`. -/
theorem crtDigitDominatingResidues_singleton (p : ℕ) (e : ℕ → ℕ) (k : ℕ) :
    crtDigitDominatingResidues {p} e k = digitDominatingResidues p k (e p) := by
  ext r
  simp

/-- Exact CRT product formula for the cardinality of `Nat.crtDigitDominatingResidues` over any
finite set `S` of primes. -/
theorem card_crtDigitDominatingResidues {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (k : ℕ) :
    (crtDigitDominatingResidues S e k).card =
      ∏ p ∈ S, ∏ i ∈ range (e p), (p - k / p ^ i % p) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [crtDigitDominatingResidues_empty, card_singleton, prod_empty]
  | insert p S' hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    set A := p ^ e p
    set B := ∏ q ∈ S', q ^ e q
    have hApos : 0 < A := pow_pos hp.pos (e p)
    have hBpos : 0 < B := prod_pos fun q hq ↦ pow_pos (hS' q hq).pos (e q)
    have hcop : A.Coprime B := Coprime.prod_right fun q hq ↦ by
      have hpq : p ≠ q := fun h ↦ hpS (h ▸ hq)
      exact ((coprime_primes hp (hS' q hq)).mpr hpq).pow (e p) (e q)
    have hprod : ∏ q ∈ insert p S', q ^ e q = A * B := prod_insert hpS
    have hcard :
        (crtDigitDominatingResidues (insert p S') e k).card =
          (digitDominatingResidues p k (e p) ×ˢ crtDigitDominatingResidues S' e k).card := by
      refine card_nbij' (fun r ↦ (r % A, r % B))
        (fun x ↦ (chineseRemainder hcop x.1 x.2).val) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨_, hdom⟩ := mem_crtDigitDominatingResidues.mp (mem_coe.mp hr)
        refine mem_coe.mpr (mem_product.mpr ⟨?_, ?_⟩)
        · exact mem_digitDominatingResidues.mpr
            ⟨mod_lt r hApos, (isDigitDominatingUpTo_mod_pow_iff p k r (e p)).mpr
              (hdom p (mem_insert_self p S'))⟩
        · refine mem_crtDigitDominatingResidues.mpr ⟨mod_lt r hBpos, fun q hq ↦ ?_⟩
          have hdvd : q ^ e q ∣ B := dvd_prod_of_mem (fun q ↦ q ^ e q) hq
          rw [← isDigitDominatingUpTo_mod_pow_iff q k (r % B) (e q), mod_mod_of_dvd r hdvd,
            isDigitDominatingUpTo_mod_pow_iff]
          exact hdom q (mem_insert_of_mem hq)
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := mem_product.mp (mem_coe.mp hab)
        obtain ⟨_, hdomA⟩ := mem_digitDominatingResidues.mp ha
        obtain ⟨_, hdomB⟩ := mem_crtDigitDominatingResidues.mp hb
        set z := chineseRemainder hcop a b
        refine mem_coe.mpr (mem_crtDigitDominatingResidues.mpr ⟨?_, fun q hq ↦ ?_⟩)
        · rw [hprod]
          exact chineseRemainder_lt_mul hcop a b hApos.ne' hBpos.ne'
        · rcases mem_insert.mp hq with rfl | hqS'
          · exact (isDigitDominatingUpTo_congr_right z.prop.1).mpr hdomA
          · have hdvd : q ^ e q ∣ B := dvd_prod_of_mem (fun q ↦ q ^ e q) hqS'
            exact (isDigitDominatingUpTo_congr_right (z.prop.2.of_dvd hdvd)).mpr (hdomB q hqS')
      · intro r hr
        obtain ⟨hrlt, _⟩ := mem_crtDigitDominatingResidues.mp (mem_coe.mp hr)
        rw [hprod] at hrlt
        have huniq := chineseRemainder_modEq_unique hcop (a := r % A) (b := r % B) (z := r)
          (mod_modEq r A).symm (mod_modEq r B).symm
        exact (huniq.eq_of_lt_of_lt hrlt
          (chineseRemainder_lt_mul hcop (r % A) (r % B) hApos.ne' hBpos.ne')).symm
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := mem_product.mp (mem_coe.mp hab)
        obtain ⟨halt, _⟩ := mem_digitDominatingResidues.mp ha
        obtain ⟨hblt, _⟩ := mem_crtDigitDominatingResidues.mp hb
        set z := chineseRemainder hcop a b
        exact Prod.ext
          ((show z.val % A = a % A from z.prop.1).trans (mod_eq_of_lt halt))
          ((show z.val % B = b % B from z.prop.2).trans (mod_eq_of_lt hblt))
    rw [hcard, card_product, card_digitDominatingResidues hp.one_le, ih hS', prod_insert hpS]

/-- For every finite set `S` of primes, `Nat.crtDigitDominatingResidues S e k` is nonempty. -/
theorem card_crtDigitDominatingResidues_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (k : ℕ) : 0 < (crtDigitDominatingResidues S e k).card := by
  rw [card_crtDigitDominatingResidues hS]
  exact prod_pos fun p hp ↦ prod_pos fun _ _ ↦ Nat.sub_pos_of_lt (mod_lt _ (hS p hp).pos)

/-- Modulo-`M` invariance (`M = ∏ p ∈ S, p ^ e p`): when `0 < M`, `n % M` belongs to
`Nat.crtDigitDominatingResidues S e k` if and only if `n` digit-dominates `k` up to `e p` in base
`p` for every `p ∈ S`. -/
theorem mod_prod_mem_crtDigitDominatingResidues_iff {S : Finset ℕ} {e : ℕ → ℕ} {k n : ℕ}
    (hM : 0 < ∏ p ∈ S, p ^ e p) :
    n % (∏ p ∈ S, p ^ e p) ∈ crtDigitDominatingResidues S e k ↔
      ∀ p ∈ S, IsDigitDominatingUpTo p k n (e p) := by
  rw [mem_crtDigitDominatingResidues, and_iff_right (mod_lt n hM)]
  refine forall₂_congr fun p hp ↦ ?_
  have hdvd : p ^ e p ∣ ∏ q ∈ S, q ^ e q := dvd_prod_of_mem (fun q ↦ q ^ e q) hp
  rw [← isDigitDominatingUpTo_mod_pow_iff p k (n % ∏ q ∈ S, q ^ e q) (e p),
    mod_mod_of_dvd n hdvd, isDigitDominatingUpTo_mod_pow_iff]

/-- Whenever `0 < ∏ p ∈ S, p ^ e p`, `k % (∏ p ∈ S, p ^ e p)` belongs to
`Nat.crtDigitDominatingResidues S e k`. -/
theorem mod_prod_self_mem_crtDigitDominatingResidues {S : Finset ℕ} {e : ℕ → ℕ} {k : ℕ}
    (hM : 0 < ∏ p ∈ S, p ^ e p) :
    k % (∏ p ∈ S, p ^ e p) ∈ crtDigitDominatingResidues S e k :=
  (mod_prod_mem_crtDigitDominatingResidues_iff hM).mpr fun p _ ↦
    IsDigitDominatingUpTo.refl p k (e p)

/-- For every finite set `S` of primes (in fact whenever `∀ p ∈ S, 1 ≤ p`), the maximal residue
`(∏ p ∈ S, p ^ e p) - 1` belongs to `Nat.crtDigitDominatingResidues S e k`. -/
theorem prod_sub_one_mem_crtDigitDominatingResidues {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p)
    (e : ℕ → ℕ) (k : ℕ) :
    (∏ p ∈ S, p ^ e p) - 1 ∈ crtDigitDominatingResidues S e k := by
  set M := ∏ p ∈ S, p ^ e p
  have hMpos : 0 < M := prod_pos fun p hp ↦ pow_pos (hS p hp) (e p)
  refine mem_crtDigitDominatingResidues.mpr ⟨Nat.sub_lt hMpos Nat.one_pos, fun p hp ↦ ?_⟩
  have hp1 : 1 ≤ p := hS p hp
  have hdvd : p ^ e p ∣ M := dvd_prod_of_mem (fun q ↦ q ^ e q) hp
  obtain ⟨c, hc⟩ := hdvd
  have hcpos : 0 < c := by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [hc] at hMpos
    · exact Nat.pos_of_ne_zero hc0
  have hPpos : 0 < p ^ e p := pow_pos hp1 (e p)
  have hsplit : M - 1 = (p ^ e p - 1) + p ^ e p * (c - 1) := by
    rw [hc, Nat.mul_sub_one]
    have hle : p ^ e p ≤ p ^ e p * c := Nat.le_mul_of_pos_right _ hcpos
    omega
  rw [← isDigitDominatingUpTo_mod_pow_iff p k (M - 1) (e p), hsplit,
    Nat.add_mul_mod_self_left, mod_eq_of_lt (Nat.sub_lt hPpos Nat.one_pos)]
  exact (mem_digitDominatingResidues.mp (pow_sub_one_mem_digitDominatingResidues hp1 k (e p))).2

/-- Bridge between simultaneous prime non-divisibility of `n.choose k` and CRT digit-dominating
residues: for prime set `S`, `k ≤ n`, and exponents `e p ≥ Nat.log p k + 1`, no prime in `S`
divides `n.choose k` if and only if `n % (∏ p ∈ S, p ^ e p) ∈ crtDigitDominatingResidues S e k`. -/
theorem forall_not_dvd_choose_iff_mod_mem_crtDigitDominatingResidues {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {e : ℕ → ℕ} {k n : ℕ} (hkn : k ≤ n)
    (he : ∀ p ∈ S, Nat.log p k + 1 ≤ e p) :
    (∀ p ∈ S, ¬ p ∣ n.choose k) ↔
      n % (∏ p ∈ S, p ^ e p) ∈ crtDigitDominatingResidues S e k := by
  have hMpos : 0 < ∏ p ∈ S, p ^ e p := prod_pos fun p hp ↦ pow_pos (hS p hp).pos (e p)
  rw [mod_prod_mem_crtDigitDominatingResidues_iff hMpos]
  refine forall₂_congr fun p hp ↦ ?_
  have hprime := hS p hp
  have hk : k < p ^ e p :=
    (lt_pow_succ_log_self hprime.one_lt k).trans_le
      (Nat.pow_le_pow_right hprime.pos (he p hp))
  rw [hprime.not_dvd_choose_iff_isDigitDominating hkn,
    isDigitDominating_iff_isDigitDominatingUpTo hk]

/-! ### Periodic Residue Counting on Intervals -/

/-- The finset of natural numbers in the half-open interval `[a, b)` whose remainder modulo `M`
belongs to the residue finset `R`. -/
def periodicResidueFilter (M : ℕ) (R : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun n ↦ n % M ∈ R)

/-- Definitional expansion of `Nat.periodicResidueFilter`. -/
theorem periodicResidueFilter_def (M : ℕ) (R : Finset ℕ) (a b : ℕ) :
    periodicResidueFilter M R a b = (Ico a b).filter (fun n ↦ n % M ∈ R) :=
  rfl

/-- Membership characterization for `Nat.periodicResidueFilter`. -/
@[simp, grind =]
theorem mem_periodicResidueFilter {M : ℕ} {R : Finset ℕ} {a b n : ℕ} :
    n ∈ periodicResidueFilter M R a b ↔ a ≤ n ∧ n < b ∧ n % M ∈ R := by
  simp [periodicResidueFilter_def, and_assoc]

/-- `Nat.periodicResidueFilter` is empty whenever `b ≤ a`. -/
theorem periodicResidueFilter_eq_empty_of_le {M : ℕ} {R : Finset ℕ} {a b : ℕ} (h : b ≤ a) :
    periodicResidueFilter M R a b = ∅ := by
  simp [periodicResidueFilter_def, Ico_eq_empty_of_le h]

/-- Monotonicity of `Nat.periodicResidueFilter` in the upper endpoint `b`. -/
theorem periodicResidueFilter_subset_of_le {M : ℕ} {R : Finset ℕ} {a b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    periodicResidueFilter M R a b₁ ⊆ periodicResidueFilter M R a b₂ := by
  intro n hn
  obtain ⟨ha, hb, hr⟩ := mem_periodicResidueFilter.mp hn
  exact mem_periodicResidueFilter.mpr ⟨ha, hb.trans_le h, hr⟩

/-- Disjoint additivity of `Nat.periodicResidueFilter` across an interior split point
`a ≤ c ≤ b`. -/
theorem card_periodicResidueFilter_add {M : ℕ} {R : Finset ℕ} {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    (periodicResidueFilter M R a b).card =
      (periodicResidueFilter M R a c).card + (periodicResidueFilter M R c b).card := by
  rw [periodicResidueFilter_def, periodicResidueFilter_def, periodicResidueFilter_def,
    ← Ico_union_Ico_eq_Ico hac hcb, filter_union, card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive a c b).mono (filter_subset _ _) (filter_subset _ _)

/-- Exact single-period count: whenever every element of `R` is strictly below `M`, every
length-`M` half-open interval `[a, a + M)` contains exactly `R.card` elements whose residue modulo
`M` lies in `R`. -/
theorem card_periodicResidueFilter_period {M : ℕ} {R : Finset ℕ} (hR : ∀ r ∈ R, r < M) (a : ℕ) :
    (periodicResidueFilter M R a (a + M)).card = R.card := by
  refine card_bij (fun n _ ↦ n % M) ?_ ?_ ?_
  · intro n hn
    exact (mem_periodicResidueFilter.mp hn).2.2
  · intro x hx y hy hxy
    obtain ⟨hxa, hxb, _⟩ := mem_periodicResidueFilter.mp hx
    obtain ⟨hya, hyb, _⟩ := mem_periodicResidueFilter.mp hy
    have hmod : x ≡ y [MOD M] := hxy
    rcases le_total x y with hle | hle
    · have hzero : y - x = 0 := eq_zero_of_dvd_of_lt ((modEq_iff_dvd' hle).mp hmod) (by omega)
      omega
    · have hzero : x - y = 0 :=
        eq_zero_of_dvd_of_lt ((modEq_iff_dvd' hle).mp hmod.symm) (by omega)
      omega
  · intro r hr
    have hmem : r ∈ (Ico a (a + M)).image (· % M) := by
      rw [image_Ico_mod]
      exact mem_range.mpr (hR r hr)
    obtain ⟨n, hn, hnr⟩ := mem_image.mp hmem
    obtain ⟨hna, hnb⟩ := mem_Ico.mp hn
    exact ⟨n, mem_periodicResidueFilter.mpr ⟨hna, hnb, hnr ▸ hr⟩, hnr⟩

/-- Exact multi-period count: whenever `R ⊆ [0, M)`, the interval `[a, a + q * M)` contains
exactly `q * R.card` elements whose residue modulo `M` lies in `R`. -/
theorem card_periodicResidueFilter_mul_period {M : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, r < M) (a q : ℕ) :
    (periodicResidueFilter M R a (a + q * M)).card = q * R.card := by
  induction q with
  | zero =>
    simp [periodicResidueFilter_eq_empty_of_le]
  | succ q ih =>
    have hsplit : a + (q + 1) * M = (a + q * M) + M := by
      rw [Nat.add_one_mul, Nat.add_assoc]
    rw [hsplit, card_periodicResidueFilter_add (Nat.le_add_right a (q * M))
      (Nat.le_add_right (a + q * M) M), ih, card_periodicResidueFilter_period hR, Nat.add_one_mul]

/-- Division-algorithm decomposition of `Nat.periodicResidueFilter` on `[a, a + N)` into `N / M`
full periods plus the trailing remainder interval `[a + (N / M) * M, a + N)`. -/
theorem card_periodicResidueFilter_add_eq {M : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, r < M) (a N : ℕ) :
    (periodicResidueFilter M R a (a + N)).card =
      (N / M) * R.card + (periodicResidueFilter M R (a + (N / M) * M) (a + N)).card := by
  have hle : (N / M) * M ≤ N := Nat.div_mul_le_self N M
  rw [card_periodicResidueFilter_add (Nat.le_add_right a _) (Nat.add_le_add_left hle a),
    card_periodicResidueFilter_mul_period hR]

/-- Lower bound from full periods: `(N / M) * R.card ≤ (periodicResidueFilter M R a (a + N)).card`
whenever `R ⊆ [0, M)`. -/
theorem mul_card_le_card_periodicResidueFilter {M : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, r < M) (a N : ℕ) :
    (N / M) * R.card ≤ (periodicResidueFilter M R a (a + N)).card := by
  rw [card_periodicResidueFilter_add_eq hR]
  exact Nat.le_add_right _ _

/-- Upper bound from `N / M + 1` periods:
`(periodicResidueFilter M R a (a + N)).card ≤ (N / M + 1) * R.card` whenever `R ⊆ [0, M)`. -/
theorem card_periodicResidueFilter_le_succ_mul {M : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, r < M) (a N : ℕ) :
    (periodicResidueFilter M R a (a + N)).card ≤ (N / M + 1) * R.card := by
  rcases eq_zero_or_pos M with rfl | hM
  · have hR0 : R = ∅ := eq_empty_of_forall_notMem fun r hr ↦ Nat.not_lt_zero r (hR r hr)
    simp [hR0, periodicResidueFilter_def]
  · have hle : N ≤ (N / M + 1) * M := by
      have hmod := mod_lt N hM
      have hdiv := div_add_mod N M
      rw [Nat.add_one_mul, Nat.mul_comm (N / M) M]
      omega
    calc
      (periodicResidueFilter M R a (a + N)).card
          ≤ (periodicResidueFilter M R a (a + (N / M + 1) * M)).card :=
            card_le_card (periodicResidueFilter_subset_of_le (Nat.add_le_add_left hle a))
      _ = (N / M + 1) * R.card := card_periodicResidueFilter_mul_period hR a (N / M + 1)

/-- Expanded upper bound `(periodicResidueFilter M R a (a + N)).card ≤ (N / M) * R.card + R.card`
whenever `R ⊆ [0, M)`. -/
theorem card_periodicResidueFilter_le_mul_add {M : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, r < M) (a N : ℕ) :
    (periodicResidueFilter M R a (a + N)).card ≤ (N / M) * R.card + R.card := by
  simpa only [Nat.add_one_mul] using card_periodicResidueFilter_le_succ_mul hR a N

/-- On any interval `[a, b)` with `k ≤ a`, filtering for simultaneous prime non-divisibility
`∀ p ∈ S, ¬ p ∣ n.choose k` coincides with `Nat.periodicResidueFilter` for the CRT digit-dominating
residue set `Nat.crtDigitDominatingResidues S e k`. -/
theorem filter_forall_not_dvd_choose_eq_periodicResidueFilter {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {e : ℕ → ℕ} {k a b : ℕ} (hka : k ≤ a)
    (he : ∀ p ∈ S, Nat.log p k + 1 ≤ e p) :
    (Ico a b).filter (fun n ↦ ∀ p ∈ S, ¬ p ∣ n.choose k) =
      periodicResidueFilter (∏ p ∈ S, p ^ e p) (crtDigitDominatingResidues S e k) a b := by
  ext n
  simp only [mem_filter, mem_Ico, mem_periodicResidueFilter, and_assoc]
  refine and_congr_right fun han ↦ and_congr_right fun _ ↦ ?_
  exact forall_not_dvd_choose_iff_mod_mem_crtDigitDominatingResidues hS (hka.trans han) he

end Nat
