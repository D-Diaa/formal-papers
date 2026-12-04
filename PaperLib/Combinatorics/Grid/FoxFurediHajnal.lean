module

public import PaperLib.Combinatorics.Grid.MarcusTardos
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Exponential Füredi–Hajnal Bounds and Hypothesis Interface

This module complements `PaperLib.Combinatorics.Grid.MarcusTardos` with:

- An unconditional single-exponential-times-logarithmic upper bound on the Füredi–Hajnal limit
  `π.furediHajnalLimit ≤ 2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1)` for every permutation
  `π : Equiv.Perm (Fin k)` (`1 ≤ k`), derived directly from the Marcus–Tardos theorem.
- The canonical hypothesis predicate `Equiv.Perm.FurediHajnalExponentialBoundHypothesis`
  asserting the existence of an absolute constant `C : ℕ` such that
  `π.furediHajnalLimit ≤ 2 ^ (C * k)` for all `k ≥ 1` and `π : Equiv.Perm (Fin k)`.
- Explicit unconditional verification of the `2 ^ (10 * k)` bound in the base cases `k = 1` and
  `k = 2`.
-/

@[expose] public section

namespace Equiv.Perm

/-- Single-exponential upper bound hypothesis for Füredi–Hajnal limits of permutations:
there exists a universal constant `C : ℕ` such that every permutation `π : Equiv.Perm (Fin k)`
of length `k ≥ 1` satisfies `π.furediHajnalLimit ≤ 2 ^ (C * k)`. -/
def FurediHajnalExponentialBoundHypothesis : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ π : Equiv.Perm (Fin k),
    π.furediHajnalLimit ≤ (2 : ℝ) ^ (C * k)

@[simp]
theorem furediHajnalExponentialBoundHypothesis_def :
    FurediHajnalExponentialBoundHypothesis ↔
      ∃ C : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ π : Equiv.Perm (Fin k),
        π.furediHajnalLimit ≤ (2 : ℝ) ^ (C * k) :=
  Iff.rfl

private theorem choose_le_pow_self (n r : ℕ) : Nat.choose n r ≤ n ^ r := by
  have h1 : Nat.choose n r ≤ Nat.factorial r * Nat.choose n r :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact le_trans h1 (Nat.descFactorial_le_pow n r)

private theorem three_mul_le_two_pow_two_mul (k : ℕ) (hk : 1 ≤ k) :
    3 * k ≤ 2 ^ (2 * k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have ih' := ih hm
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        norm_num
        ring
      have h3m : 3 ≤ 3 * m := by omega
      omega

/-- Any `3 * k * 2 ^ (8 * k)` upper bound on Füredi–Hajnal limits implies
`FurediHajnalExponentialBoundHypothesis` with constant `C = 10`. -/
theorem furediHajnalExponentialBoundHypothesis_of_three_mul_pow
    (h : ∀ (k : ℕ), 1 ≤ k → ∀ π : Equiv.Perm (Fin k),
      π.furediHajnalLimit ≤ (3 * k * 2 ^ (8 * k) : ℝ)) :
    FurediHajnalExponentialBoundHypothesis := by
  refine ⟨10, fun k hk π ↦ ?_⟩
  have hle : (3 * k * 2 ^ (8 * k) : ℝ) ≤ (2 : ℝ) ^ (10 * k) := by
    have hnat : 3 * k * 2 ^ (8 * k) ≤ 2 ^ (10 * k) := by
      calc 3 * k * 2 ^ (8 * k)
          ≤ 2 ^ (2 * k) * 2 ^ (8 * k) := Nat.mul_le_mul_right _ (three_mul_le_two_pow_two_mul k hk)
        _ = 2 ^ (2 * k + 8 * k) := (pow_add 2 (2 * k) (8 * k)).symm
        _ = 2 ^ (10 * k) := by ring_nf
    exact_mod_cast hnat
  exact le_trans (h k hk π) hle

/-- Unconditional Marcus–Tardos exponential bound on the Füredi–Hajnal limit:
for every `k ≥ 1` and `π : Equiv.Perm (Fin k)`,
`π.furediHajnalLimit ≤ 2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1)`. -/
theorem furediHajnalLimit_le_two_pow_mul_log {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) :
    π.furediHajnalLimit ≤ (2 : ℝ) ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1) := by
  have hmt := furediHajnalLimit_le_marcus_tardos hk π
  have hnat : 2 * k ^ 4 * Nat.choose (k ^ 2) k ≤ 2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1) := by
    have hk_le : k ≤ 2 ^ (Nat.log 2 k + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) k)
    have hchoose : Nat.choose (k ^ 2) k ≤ (k ^ 2) ^ k := choose_le_pow_self (k ^ 2) k
    have h1 : 2 * k ^ 4 * Nat.choose (k ^ 2) k ≤ 2 * k ^ (2 * k + 4) := by
      calc 2 * k ^ 4 * Nat.choose (k ^ 2) k
          ≤ 2 * k ^ 4 * (k ^ 2) ^ k := Nat.mul_le_mul_left _ hchoose
        _ = 2 * (k ^ 4 * k ^ (2 * k)) := by rw [← pow_mul]; ring
        _ = 2 * k ^ (2 * k + 4) := by rw [← pow_add]; ring_nf
    have h2 : 2 * k ^ (2 * k + 4) ≤ 2 * (2 ^ (Nat.log 2 k + 1)) ^ (2 * k + 4) :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk_le _)
    have h3 : 2 * (2 ^ (Nat.log 2 k + 1)) ^ (2 * k + 4) =
        2 ^ ((2 * k + 4) * (Nat.log 2 k + 1) + 1) := by
      rw [← pow_mul, Nat.mul_comm (Nat.log 2 k + 1) (2 * k + 4), pow_succ']
    exact le_trans h1 (h3 ▸ h2)
  exact le_trans hmt (by exact_mod_cast hnat)

/-- Unconditional verification of the `2 ^ (10 * k)` Füredi–Hajnal bound for `k = 1`. -/
theorem furediHajnalLimit_one_le (π : Equiv.Perm (Fin 1)) :
    π.furediHajnalLimit ≤ (2 : ℝ) ^ (10 * 1) := by
  have h := furediHajnalLimit_le_two_pow_mul_log (k := 1) le_rfl π
  have hexp : (2 : ℝ) ^ ((2 * 1 + 4) * (Nat.log 2 1 + 1) + 1) ≤ (2 : ℝ) ^ (10 * 1) := by
    have hlog : Nat.log 2 1 = 0 := by decide
    rw [hlog]
    norm_num
  exact le_trans h hexp

/-- Unconditional verification of the `2 ^ (10 * k)` Füredi–Hajnal bound for `k = 2`. -/
theorem furediHajnalLimit_fin_two_le (π : Equiv.Perm (Fin 2)) :
    π.furediHajnalLimit ≤ (2 : ℝ) ^ (10 * 2) := by
  have h := furediHajnalLimit_le_two_pow_mul_log (k := 2) (by omega) π
  have hexp : (2 : ℝ) ^ ((2 * 2 + 4) * (Nat.log 2 2 + 1) + 1) ≤ (2 : ℝ) ^ (10 * 2) := by
    have hlog : Nat.log 2 2 = 1 := by decide
    rw [hlog]
    norm_num
  exact le_trans h hexp

end Equiv.Perm
