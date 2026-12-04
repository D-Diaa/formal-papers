module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Signed Binomial Triangle (OEIS A119258)

This module defines the weighted Pascal-type triangular array `T(n, k)` (OEIS A119258) with unit
boundary values `T(n, 0) = 1` and `T(n, k) = 1` for `n ≤ k`, and interior recurrence
`T(n, k) = 2 * T(n - 1, k - 1) + T(n - 1, k)` for `0 < k < n`. We prove uniqueness from the
boundary and recurrence relations, define the explicit binomial sum
`∑ i ∈ Finset.range (k + 1), n.choose i * (n - 1 - i).choose (k - i)`,
and show that the two coincide on the entire strict lower triangle `k < n` for `1 ≤ n`.

All proofs use only standard Lean axioms.

## Main Definitions
- `Combinatorics.signedBinomialTriangle`: the OEIS A119258 triangular array `T(n, k)`.
- `Combinatorics.signedBinomialSum`: the explicit binomial convolution sum
  `∑ i ∈ Finset.range (k + 1), n.choose i * (n - 1 - i).choose (k - i)`.

## Main Results
- `Combinatorics.eq_signedBinomialTriangle_of_recurrence`: uniqueness of any array satisfying the
  boundary conditions and `(2, 1)`-weighted Pascal recurrence on `k ≤ n`.
- `Combinatorics.signedBinomialSum_pred_self`: sub-diagonal evaluation
  `signedBinomialSum m (m - 1) = 2 ^ m - 1` for `1 ≤ m`.
- `Combinatorics.signedBinomialSum_succ_succ`: `(2, 1)`-weighted Pascal recurrence for
  `signedBinomialSum` when `j + 1 < n`.
- `Combinatorics.signedBinomialTriangle_eq_signedBinomialSum`: equality of
  `signedBinomialTriangle n k` and `signedBinomialSum n k` for `1 ≤ n` and `k < n`.
- `Combinatorics.signedBinomialTriangle_witnesses`: concrete evaluations and boundary sharpness
  checks.
-/

public section

namespace Combinatorics

/-! ### OEIS A119258 triangular array and recurrence API -/

section SignedBinomialTriangle

/-- The OEIS A119258 triangular array `T(n, k)`, satisfying `T(n, 0) = 1`, `T(n, k) = 1` for
`n ≤ k`, and `T(n, k) = 2 * T(n - 1, k - 1) + T(n - 1, k)` for `0 < k < n`. -/
@[expose] def signedBinomialTriangle : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k =>
    if n ≤ k then 1
    else
      match n with
      | 0 => 1
      | n' + 1 => 2 * signedBinomialTriangle n' (k - 1) + signedBinomialTriangle n' k

/-- Explicit piecewise defining equation for `signedBinomialTriangle`. -/
theorem signedBinomialTriangle_def (n k : ℕ) :
    signedBinomialTriangle n k =
      if k = 0 ∨ n ≤ k then 1
      else 2 * signedBinomialTriangle (n - 1) (k - 1) + signedBinomialTriangle (n - 1) k := by
  cases k with
  | zero => simp [signedBinomialTriangle]
  | succ k' =>
    cases n with
    | zero => simp [signedBinomialTriangle]
    | succ n' =>
      rw [signedBinomialTriangle]
      · by_cases h : n' + 1 ≤ k' + 1
        · simp [h]
        · have h' : ¬ (k' + 1 = 0 ∨ n' + 1 ≤ k' + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'),
            Nat.add_sub_cancel, Nat.add_sub_cancel]
      · omega

/-- Left boundary value `signedBinomialTriangle n 0 = 1`. -/
@[simp, grind =] theorem signedBinomialTriangle_zero_right (n : ℕ) :
    signedBinomialTriangle n 0 = 1 := by
  simp [signedBinomialTriangle_def]

/-- Upper-triangular boundary value `signedBinomialTriangle n k = 1` whenever `n ≤ k`. -/
@[simp, grind =] theorem signedBinomialTriangle_eq_one_of_le {n k : ℕ} (h : n ≤ k) :
    signedBinomialTriangle n k = 1 := by
  rw [signedBinomialTriangle_def]
  simp [h]

/-- Diagonal boundary value `signedBinomialTriangle n n = 1`. -/
theorem signedBinomialTriangle_self (n : ℕ) : signedBinomialTriangle n n = 1 :=
  signedBinomialTriangle_eq_one_of_le le_rfl

/-- Successor recurrence
`signedBinomialTriangle (n + 1) (k + 1) = 2 * signedBinomialTriangle n k +
signedBinomialTriangle n (k + 1)` whenever `k + 1 < n + 1`. -/
theorem signedBinomialTriangle_succ_succ_of_lt {n k : ℕ} (hk : k + 1 < n + 1) :
    signedBinomialTriangle (n + 1) (k + 1) =
      2 * signedBinomialTriangle n k + signedBinomialTriangle n (k + 1) := by
  have hne : ¬ (k + 1 = 0 ∨ n + 1 ≤ k + 1) := by omega
  rw [signedBinomialTriangle_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- Interior recurrence
`signedBinomialTriangle n k = 2 * signedBinomialTriangle (n - 1) (k - 1) +
signedBinomialTriangle (n - 1) k` for `0 < k < n`. -/
theorem signedBinomialTriangle_recurrence {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    signedBinomialTriangle n k =
      2 * signedBinomialTriangle (n - 1) (k - 1) + signedBinomialTriangle (n - 1) k := by
  have hne : ¬ (k = 0 ∨ n ≤ k) := by omega
  rw [signedBinomialTriangle_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Uniqueness from boundary values and the `(2, 1)`-weighted Pascal recurrence: any array
`T : ℕ → ℕ → ℕ` with `T n 0 = 1`, `T n n = 1`, and
`T n k = 2 * T (n - 1) (k - 1) + T (n - 1) k` for `0 < k < n` agrees with
`signedBinomialTriangle n k` for all `k ≤ n`. -/
theorem eq_signedBinomialTriangle_of_recurrence {T : ℕ → ℕ → ℕ}
    (h0 : ∀ n, T n 0 = 1) (hself : ∀ n, T n n = 1)
    (hrec : ∀ n k, 0 < k → k < n → T n k = 2 * T (n - 1) (k - 1) + T (n - 1) k)
    {n k : ℕ} (hk : k ≤ n) : T n k = signedBinomialTriangle n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rw [h0 0, signedBinomialTriangle_zero_right]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [h0, signedBinomialTriangle_zero_right]
    · rcases eq_or_lt_of_le hk with rfl | hkn
      · rw [hself, signedBinomialTriangle_self]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hrec (n + 1) (j + 1) hkpos hkn, signedBinomialTriangle_succ_succ_of_lt hkn]
        simp [ih (by omega : j ≤ n), ih (by omega : j + 1 ≤ n)]

end SignedBinomialTriangle

/-! ### Explicit binomial convolution sum and Pascal-type recurrence -/

section SignedBinomialSum

/-- Explicit binomial convolution sum
`∑ i ∈ Finset.range (k + 1), n.choose i * (n - 1 - i).choose (k - i)`. -/
@[expose] def signedBinomialSum (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), n.choose i * (n - 1 - i).choose (k - i)

/-- Defining formula for `signedBinomialSum`. -/
theorem signedBinomialSum_def (n k : ℕ) :
    signedBinomialSum n k =
      ∑ i ∈ Finset.range (k + 1), n.choose i * (n - 1 - i).choose (k - i) := rfl

/-- Base evaluation `signedBinomialSum n 0 = 1`. -/
@[simp, grind =] theorem signedBinomialSum_zero_right (n : ℕ) : signedBinomialSum n 0 = 1 := by
  simp [signedBinomialSum_def]

/-- Sub-diagonal evaluation `signedBinomialSum m (m - 1) = 2 ^ m - 1` for every `1 ≤ m`. -/
theorem signedBinomialSum_pred_self {m : ℕ} (hm : 1 ≤ m) :
    signedBinomialSum m (m - 1) = 2 ^ m - 1 := by
  rw [signedBinomialSum_def, show m - 1 + 1 = m by omega]
  have hterm : ∀ i ∈ Finset.range m,
      m.choose i * (m - 1 - i).choose (m - 1 - i) = m.choose i := fun i _ ↦ by
    rw [Nat.choose_self, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have hsum := Nat.sum_range_choose m
  rw [Finset.sum_range_succ, Nat.choose_self] at hsum
  exact Nat.eq_sub_of_add_eq hsum

/-- Weighted Pascal recurrence
`signedBinomialSum (n + 1) (j + 1) = 2 * signedBinomialSum n j + signedBinomialSum n (j + 1)`
whenever `j + 1 < n`. -/
theorem signedBinomialSum_succ_succ {n j : ℕ} (hj : j + 1 < n) :
    signedBinomialSum (n + 1) (j + 1) =
      2 * signedBinomialSum n j + signedBinomialSum n (j + 1) := by
  have hadd : signedBinomialSum n j + signedBinomialSum n (j + 1) =
      ∑ i ∈ Finset.range (j + 2), n.choose i * (n - i).choose (j + 1 - i) := by
    rw [signedBinomialSum_def, signedBinomialSum_def]
    nth_rw 2 [Finset.sum_range_succ]
    rw [← Nat.add_assoc, ← Finset.sum_add_distrib]
    have hhead : ∑ i ∈ Finset.range (j + 1),
        (n.choose i * (n - 1 - i).choose (j - i) +
          n.choose i * (n - 1 - i).choose (j + 1 - i)) =
        ∑ i ∈ Finset.range (j + 1), n.choose i * (n - i).choose (j + 1 - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← Nat.mul_add, show n - i = (n - 1 - i) + 1 by omega,
        show j + 1 - i = (j - i) + 1 by omega, Nat.choose_succ_succ]
    rw [hhead]
    nth_rw 2 [Finset.sum_range_succ]
    simp
  rw [two_mul, Nat.add_assoc, hadd, signedBinomialSum_def, signedBinomialSum_def]
  rw [Finset.sum_range_succ' (fun i ↦ (n + 1).choose i * (n + 1 - 1 - i).choose (j + 1 - i))]
  rw [Finset.sum_range_succ' (fun i ↦ n.choose i * (n - i).choose (j + 1 - i))]
  rw [← Nat.add_assoc, ← Finset.sum_add_distrib]
  have hmain : ∑ i ∈ Finset.range (j + 1),
      (n.choose i * (n - 1 - i).choose (j - i) +
        n.choose (i + 1) * (n - (i + 1)).choose (j + 1 - (i + 1))) =
      ∑ i ∈ Finset.range (j + 1),
        (n + 1).choose (i + 1) * (n + 1 - 1 - (i + 1)).choose (j + 1 - (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n - (i + 1) = n - 1 - i by omega,
      show n + 1 - 1 - (i + 1) = n - 1 - i by omega,
      show j + 1 - (i + 1) = j - i by omega,
      ← Nat.add_mul, Nat.choose_succ_succ]
  rw [hmain]
  simp

end SignedBinomialSum

/-! ### Closed-form identification and concrete witnesses -/

section MainTheorem

/-- For every `1 ≤ n` and `k < n`, the triangular array entry `signedBinomialTriangle n k` equals
the binomial sum `signedBinomialSum n k`. -/
theorem signedBinomialTriangle_eq_signedBinomialSum {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    signedBinomialTriangle n k = signedBinomialSum n k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ m hm ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hkn
      · rw [signedBinomialTriangle_recurrence hkpos (Nat.lt_succ_self k), Nat.succ_sub_one,
          ih (by omega), signedBinomialTriangle_self, signedBinomialSum_pred_self hm]
        have hsucc := signedBinomialSum_pred_self (show 1 ≤ k + 1 by omega)
        rw [Nat.add_sub_cancel] at hsucc
        rw [hsucc]
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
        rw [pow_succ']
        omega
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [signedBinomialTriangle_succ_succ_of_lt (by omega), ih (by omega), ih hkn,
          signedBinomialSum_succ_succ hkn]

/-- Concrete evaluations and boundary sharpness checks for `signedBinomialTriangle` and
`signedBinomialSum`, demonstrating that the `1 ≤ m`, `k < n`, and `j + 1 < n` hypotheses cannot
be omitted. -/
theorem signedBinomialTriangle_witnesses :
    signedBinomialTriangle 0 0 = 1 ∧
      signedBinomialTriangle 3 1 = 5 ∧
      signedBinomialTriangle 4 0 = 1 ∧
      signedBinomialTriangle 4 1 = 7 ∧
      signedBinomialTriangle 4 2 = 17 ∧
      signedBinomialTriangle 4 3 = 15 ∧
      signedBinomialTriangle 4 4 = 1 ∧
      signedBinomialTriangle 5 2 = 31 ∧
      signedBinomialSum 4 2 = 17 ∧
      signedBinomialSum 5 2 = 31 ∧
      signedBinomialTriangle 5 2 =
        2 * signedBinomialTriangle 4 1 + signedBinomialTriangle 4 2 ∧
      signedBinomialSum 0 (0 - 1) ≠ 2 ^ 0 - 1 ∧
      signedBinomialTriangle 0 1 ≠ signedBinomialSum 0 1 ∧
      signedBinomialTriangle 2 3 ≠ signedBinomialSum 2 3 ∧
      signedBinomialSum 2 2 ≠ 2 * signedBinomialSum 1 1 + signedBinomialSum 1 2 := by
  refine ⟨by simp, by decide, by simp, by decide, by decide, by decide,
    signedBinomialTriangle_self 4, by decide, by decide, by decide,
    signedBinomialTriangle_recurrence (by omega) (by omega),
    by decide, by decide, by decide, by decide⟩

end MainTheorem

end Combinatorics
