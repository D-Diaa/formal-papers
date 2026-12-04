/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.CarmichaelNumber.DigitSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Analytic.DigitSumGowers
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Digit Sums, Carry Propagation, and Gelfond's Theorem in Arithmetic Progressions

This module develops the positional arithmetic of truncated base-$q$ digit sums and carry
propagation, together with A. O. Gelfond's uniform exponential-sum bound and equidistribution
theorem for the sum-of-digits function $s_q(n)$ (`Nat.digitSum`) in arithmetic progressions,
proved unconditionally under standard Lean axioms in `namespace PaperLib.NumberTheory.Analytic`.

## Main definitions

- `PaperLib.NumberTheory.Analytic.digitSumWindow`: signed difference
  `(Nat.digitSumTrunc q β n : ℤ) - Nat.digitSumTrunc q α n` between truncated base-$q$ digit
  sums.
- `PaperLib.NumberTheory.Analytic.gelfondLambda`: Gelfond's savings exponent
  $\lambda(q, b) = \frac{1}{2 \log q} \log\!\left(q \cdot
    \frac{\sin(\pi / (2 b))}{\sin(\pi / (2 b q))}\right) \in (\tfrac{1}{2}, 1)$.

## Main results

- `PaperLib.NumberTheory.Analytic.digitSum_eq_add_div`,
  `PaperLib.NumberTheory.Analytic.digitSum_add_pow_mul`,
  `PaperLib.NumberTheory.Analytic.digitSum_eq_add_div_pow`: positional splitting identities for
  `Nat.digitSum`.
- `PaperLib.NumberTheory.Analytic.digitSumTrunc_eq_add_div_pow`,
  `PaperLib.NumberTheory.Analytic.digitSumWindow_eq_digitSumTrunc_div`,
  `PaperLib.NumberTheory.Analytic.digitSumTrunc_cutting`: truncation splitting, window
  evaluation, and cutting identity.
- `PaperLib.NumberTheory.Analytic.card_filter_digitSum_sub_ne_digitSumTrunc_sub_lt`: carry
  propagation bound along linear sequences $\lfloor \alpha n + \beta \rfloor$.
- `PaperLib.NumberTheory.Analytic.half_lt_gelfondLambda`,
  `PaperLib.NumberTheory.Analytic.gelfondLambda_lt_one`: bounds $1 / 2 < \lambda(q, b) < 1$.
- `PaperLib.NumberTheory.Analytic.norm_sum_range_stdExp_le_div_sin`,
  `PaperLib.NumberTheory.Analytic.norm_sum_Ico_digitSum_stdExp_le`: single-digit trigonometric
  bound and Gelfond's uniform power-saving exponential-sum estimate on intervals $[Y, Z)$.
- `PaperLib.NumberTheory.Analytic.abs_card_Ico_digitSum_progression_sub_le`,
  `PaperLib.NumberTheory.Analytic.abs_card_digitSum_progression_sub_le`,
  `PaperLib.NumberTheory.Analytic.gelfond_theorem`: Gelfond's 1968 uniform equidistribution
  theorem for $s_q(n) \bmod b$ in arithmetic progressions $n \equiv r \pmod m$ whenever
  $\gcd(b, q - 1) = 1$.

## References

* A. O. Gelfond, *Sur les nombres qui ont des propriétés additives et multiplicatives données*,
  Acta Arith. 13 (1967/68), 259–265, doi:10.4064/aa-13-3-259-265.
* C. Mauduit and J. Rivat, *Sur un problème de Gelfond : la somme des chiffres des nombres
  premiers*, Ann. of Math. (2) 171 (2010), 1591–1646, doi:10.4007/annals.2010.171.1591.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (2015), American
  Mathematical Society, GSM 163, doi:10.1090/gsm/163.

## Tags

digit sum, truncated digit sum, carry propagation, exponential sum, Gelfond theorem,
arithmetic progressions
-/

public section

namespace PaperLib.NumberTheory.Analytic

open Nat (digitSum digitSum_def digitSum_zero digitSumTrunc)

/-! ### Truncated Base-$q$ Digit Sums and Carry Propagation -/

/-- One-step base-`q` recurrence for `Nat.digitSum`: splitting off the units digit `n % q`. -/
theorem digitSum_eq_add_div {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    digitSum q n = digitSum q (n / q) + n % q := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [digitSum_zero]
  · rw [digitSum_def, digitSum_def, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn),
      List.sum_cons, add_comm]

/-- Adding a single base-`q` digit `d < q` to a multiple `q * m` adds `d` to the digit sum. -/
theorem digitSum_add_mul {q d m : ℕ} (hq : 2 ≤ q) (hd : d < q) :
    digitSum q (d + q * m) = d + digitSum q m := by
  have hq0 : 0 < q := by omega
  rw [digitSum_eq_add_div hq, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hd, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, add_comm]

/-- Positional additivity of `Nat.digitSum` across `q ^ α` when `n < q ^ α`. -/
theorem digitSum_add_pow_mul {q α n m : ℕ} (hq : 2 ≤ q) (hn : n < q ^ α) :
    digitSum q (n + q ^ α * m) = digitSum q n + digitSum q m := by
  induction α generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [hn0, digitSum_zero]
  | succ α ih =>
    have hq0 : 0 < q := by omega
    have hdiv : n / q < q ^ α := by
      rw [Nat.div_lt_iff_lt_mul hq0]; simpa [pow_succ, mul_comm] using hn
    have hdecomp : n + q ^ (α + 1) * m = n % q + q * (n / q + q ^ α * m) := by
      have h1 := Nat.mod_add_div n q
      have h2 : q ^ (α + 1) = q * q ^ α := by rw [pow_succ, mul_comm]
      rw [h2]; linarith
    rw [hdecomp, digitSum_add_mul hq (Nat.mod_lt n hq0), ih hdiv, digitSum_eq_add_div hq n]
    omega

/-- Splitting `Nat.digitSum q n` at position `α` into `n % q ^ α` and `n / q ^ α`. -/
theorem digitSum_eq_add_div_pow {q : ℕ} (hq : 2 ≤ q) (α n : ℕ) :
    digitSum q n = digitSum q (n % q ^ α) + digitSum q (n / q ^ α) := by
  have h := digitSum_add_pow_mul hq (Nat.mod_lt n (pow_pos (by omega) α)) (m := n / q ^ α)
  rwa [Nat.mod_add_div] at h

/-- Definitional characterization of `Nat.digitSumTrunc` via `Nat.digitSum`. -/
theorem digitSumTrunc_def' (q α n : ℕ) : digitSumTrunc q α n = digitSum q (n % q ^ α) := by rfl

/-- The `0`-truncated base-`q` digit sum vanishes identically. -/
theorem digitSumTrunc_zero (q n : ℕ) : digitSumTrunc q 0 n = 0 := by
  rw [digitSumTrunc_def', pow_zero, Nat.mod_one, digitSum_zero]

/-- The truncated base-`q` digit sum of `0` vanishes identically. -/
theorem digitSumTrunc_zero_right (q α : ℕ) : digitSumTrunc q α 0 = 0 := by
  simp [digitSumTrunc_def']

/-- Adding a multiple of `q ^ α` on the right preserves `Nat.digitSumTrunc q α`. -/
@[simp] theorem digitSumTrunc_add_mul_pow (q α n k : ℕ) :
    digitSumTrunc q α (n + k * q ^ α) = digitSumTrunc q α n := by simp [digitSumTrunc_def']

/-- Adding `q ^ α * k` preserves `Nat.digitSumTrunc q α`. -/
@[simp] theorem digitSumTrunc_add_pow_mul (q α n k : ℕ) :
    digitSumTrunc q α (n + q ^ α * k) = digitSumTrunc q α n := by simp [digitSumTrunc_def']

/-- When `n < q ^ α`, `digitSumTrunc q α n` equals `digitSum q n`. -/
theorem digitSumTrunc_of_lt {q α n : ℕ} (hn : n < q ^ α) :
    digitSumTrunc q α n = digitSum q n := by rw [digitSumTrunc_def', Nat.mod_eq_of_lt hn]

/-- The truncated digit sum never exceeds the full digit sum for base `q ≥ 2`. -/
theorem digitSumTrunc_le_digitSum {q : ℕ} (hq : 2 ≤ q) (α n : ℕ) :
    digitSumTrunc q α n ≤ digitSum q n := by
  rw [digitSumTrunc_def', digitSum_eq_add_div_pow hq α n]; exact Nat.le_add_right _ _

/-- One-step recurrence for `Nat.digitSumTrunc` peeling off the lowest base-`q` digit. -/
theorem digitSumTrunc_succ {q α n : ℕ} (hq : 2 ≤ q) (hα : 1 ≤ α) :
    digitSumTrunc q α n = digitSumTrunc q (α - 1) (n / q) + n % q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα
  have hmod : n % q ^ (k + 1) = n % q + q * ((n / q) % q ^ k) := by
    rw [pow_succ, mul_comm]
    have hdecomp := (Nat.mod_add_div (n % (q * q ^ k)) q).symm
    rwa [Nat.mod_mod_of_dvd n (dvd_mul_right q (q ^ k)), Nat.mod_mul_right_div_self] at hdecomp
  rw [digitSumTrunc_def', hmod, digitSum_add_mul hq (Nat.mod_lt n (by omega)), add_comm]
  simp [digitSumTrunc_def']

/-- Splitting a truncated digit sum `digitSumTrunc q β n` at an intermediate position `α ≤ β`. -/
theorem digitSumTrunc_eq_add_div_pow {q α β : ℕ} (hq : 2 ≤ q) (hαβ : α ≤ β) (n : ℕ) :
    digitSumTrunc q β n = digitSumTrunc q α n + digitSumTrunc q (β - α) (n / q ^ α) := by
  have hpow : q ^ β = q ^ α * q ^ (β - α) := by rw [← pow_add, Nat.add_sub_of_le hαβ]
  rw [digitSumTrunc_def', digitSum_eq_add_div_pow hq α (n % q ^ β),
    Nat.mod_mod_of_dvd n (pow_dvd_pow q hαβ), hpow, Nat.mod_mul_right_div_self,
    ← digitSumTrunc_def', ← digitSumTrunc_def']

/-- Monotonicity of `Nat.digitSumTrunc` in the truncation length `α ≤ β` for `q ≥ 2`. -/
theorem digitSumTrunc_mono {q α β : ℕ} (hq : 2 ≤ q) (hαβ : α ≤ β) (n : ℕ) :
    digitSumTrunc q α n ≤ digitSumTrunc q β n := by
  rw [digitSumTrunc_eq_add_div_pow hq hαβ n]; exact Nat.le_add_right _ _

/-- Signed digit-sum window `(digitSumTrunc q β n : ℤ) - digitSumTrunc q α n`. -/
def digitSumWindow (q α β n : ℕ) : ℤ := (digitSumTrunc q β n : ℤ) - digitSumTrunc q α n

/-- Definitional equation for `PaperLib.NumberTheory.Analytic.digitSumWindow`. -/
theorem digitSumWindow_def (q α β n : ℕ) :
    digitSumWindow q α β n = (digitSumTrunc q β n : ℤ) - digitSumTrunc q α n := by rfl

/-- The empty digit-sum window `[α, α)` vanishes identically. -/
@[simp] theorem digitSumWindow_self (q α n : ℕ) : digitSumWindow q α α n = 0 := by
  simp [digitSumWindow_def]

/-- The digit-sum window of `0` vanishes identically. -/
@[simp] theorem digitSumWindow_zero_right (q α β : ℕ) : digitSumWindow q α β 0 = 0 := by
  simp [digitSumWindow_def]

/-- For `q ≥ 2` and `α ≤ β`, `digitSumWindow q α β n` equals the truncated digit sum of
`n / q ^ α` of length `β - α`. -/
theorem digitSumWindow_eq_digitSumTrunc_div {q α β : ℕ} (hq : 2 ≤ q) (hαβ : α ≤ β) (n : ℕ) :
    digitSumWindow q α β n = (digitSumTrunc q (β - α) (n / q ^ α) : ℤ) := by
  rw [digitSumWindow_def, digitSumTrunc_eq_add_div_pow hq hαβ n]; push_cast; ring

/-- Cutting identity: adding `q ^ α * u₁` leaves the lowest `α` digits unchanged, so the
difference in `digitSumTrunc q β` equals the difference in `digitSumWindow q α β`. -/
theorem digitSumTrunc_cutting (q α β u₀ u₁ : ℕ) :
    (digitSumTrunc q β (u₀ + q ^ α * u₁) : ℤ) - digitSumTrunc q β u₀ =
      digitSumWindow q α β (u₀ + q ^ α * u₁) - digitSumWindow q α β u₀ := by
  simp only [digitSumWindow_def, digitSumTrunc_add_pow_mul]; ring

private lemma floor_div_nat_eq_floor_div {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : 0 < M) :
    ⌊x⌋₊ / M = ⌊x / (M : ℝ)⌋₊ := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine Nat.le_antisymm ?_ ?_
  · rw [Nat.le_floor_iff (div_nonneg hx hMR.le), le_div_iff₀ hMR]
    calc ((⌊x⌋₊ / M : ℕ) : ℝ) * (M : ℝ) = (((⌊x⌋₊ / M) * M : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self ⌊x⌋₊ M)
      _ ≤ x := Nat.floor_le hx
  · rw [Nat.le_div_iff_mul_le hM, Nat.le_floor_iff hx]
    calc ((⌊x / (M : ℝ)⌋₊ * M : ℕ) : ℝ) = (⌊x / (M : ℝ)⌋₊ : ℝ) * (M : ℝ) := by push_cast; ring
      _ ≤ (x / (M : ℝ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hx hMR.le)) hMR.le
      _ = x := div_mul_cancel₀ x hMR.ne'

private lemma sum_Ico_shift_sub (f : ℕ → ℤ) (n₀ N r : ℕ) :
    ∑ n ∈ Finset.Ico n₀ (n₀ + N), (f (n + r) - f n) =
      ∑ j ∈ Finset.range r, (f (n₀ + N + j) - f (n₀ + j)) := by
  have h1 : ∑ n ∈ Finset.Ico n₀ (n₀ + N + r), f n =
      ∑ n ∈ Finset.Ico n₀ (n₀ + N), f n + ∑ j ∈ Finset.range r, f (n₀ + N + j) := by
    rw [← Finset.sum_Ico_consecutive f (by omega : n₀ ≤ n₀ + N) (by omega)]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, show n₀ + N + r - (n₀ + N) = r by omega]
  have h2 : ∑ n ∈ Finset.Ico n₀ (n₀ + N + r), f n =
      ∑ j ∈ Finset.range r, f (n₀ + j) + ∑ n ∈ Finset.Ico n₀ (n₀ + N), f (n + r) := by
    rw [← Finset.sum_Ico_consecutive f (by omega : n₀ ≤ n₀ + r) (by omega)]
    congr 1
    · rw [Finset.sum_Ico_eq_sum_range, show n₀ + r - n₀ = r by omega]
    · rw [show n₀ + N + r = n₀ + r + N by omega, Finset.sum_Ico_eq_sum_range,
        Finset.sum_Ico_eq_sum_range, show n₀ + r + N - (n₀ + r) = N by omega,
        show n₀ + N - n₀ = N by omega]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg f (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith

/-- Carry-propagation bound: in an interval `[n₀, n₀ + N)` of length `N`, the number of integers
`n` at which the difference of full base-`q` digit sums of `⌊α * (n + r) + β⌋₊` and
`⌊α * n + β⌋₊` disagrees with the difference of their `lam`-digit truncations is strictly less
than `r * (N * α / q ^ lam + 1)`. -/
theorem card_filter_digitSum_sub_ne_digitSumTrunc_sub_lt
    {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (lam N n₀ : ℕ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (((Finset.Ico n₀ (n₀ + N)).filter fun n : ℕ ↦
      (digitSum q ⌊α * ((n : ℝ) + r) + β⌋₊ : ℤ) - digitSum q ⌊α * (n : ℝ) + β⌋₊ ≠
        (digitSumTrunc q lam ⌊α * ((n : ℝ) + r) + β⌋₊ : ℤ) -
          digitSumTrunc q lam ⌊α * (n : ℝ) + β⌋₊).card : ℝ) <
      (r : ℝ) * ((N : ℝ) * α / (q : ℝ) ^ lam + 1) := by
  let u : ℕ → ℕ := fun m ↦ ⌊α * (m : ℝ) + β⌋₊
  let d : ℕ → ℕ := fun m ↦ u m / q ^ lam
  let F : ℕ → ℝ := fun m ↦ (α * (m : ℝ) + β) / (q : ℝ) ^ lam
  have hpow : 0 < q ^ lam := pow_pos (by omega) lam
  have hd_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → d m₁ ≤ d m₂ := fun m₁ m₂ hm ↦
    Nat.div_le_div_right (Nat.floor_mono (by
      have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm; nlinarith))
  have hd_eq : ∀ m : ℕ, d m = ⌊F m⌋₊ := fun m ↦ by
    simpa only [d, u, F, Nat.cast_pow] using floor_div_nat_eq_floor_div (by positivity) hpow
  let S := (Finset.Ico n₀ (n₀ + N)).filter fun n : ℕ ↦
    (digitSum q ⌊α * ((n : ℝ) + r) + β⌋₊ : ℤ) - digitSum q ⌊α * (n : ℝ) + β⌋₊ ≠
      (digitSumTrunc q lam ⌊α * ((n : ℝ) + r) + β⌋₊ : ℤ) -
        digitSumTrunc q lam ⌊α * (n : ℝ) + β⌋₊
  have hcard_le : (S.card : ℤ) ≤ ∑ n ∈ Finset.Ico n₀ (n₀ + N), ((d (n + r) : ℤ) - d n) := by
    calc (S.card : ℤ) = ∑ _n ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ n ∈ S, ((d (n + r) : ℤ) - d n) := Finset.sum_le_sum fun n hn ↦ by
          have hne : (digitSum q (u (n + r)) : ℤ) - digitSum q (u n) ≠
              (digitSumTrunc q lam (u (n + r)) : ℤ) - digitSumTrunc q lam (u n) := by
            simpa only [u, Nat.cast_add] using (Finset.mem_filter.mp hn).2
          have hdn : d (n + r) ≠ d n := fun heq ↦ hne <| by
            have h1 : (digitSum q (u (n + r)) : ℤ) =
                (digitSumTrunc q lam (u (n + r)) : ℤ) + digitSum q (d (n + r)) := by
              rw [digitSumTrunc_def']; exact_mod_cast digitSum_eq_add_div_pow hq lam (u (n + r))
            have h2 : (digitSum q (u n) : ℤ) =
                (digitSumTrunc q lam (u n) : ℤ) + digitSum q (d n) := by
              rw [digitSumTrunc_def']; exact_mod_cast digitSum_eq_add_div_pow hq lam (u n)
            rw [h1, h2, heq]; ring
          have := hd_mono n (n + r) (Nat.le_add_right n r); omega
      _ ≤ ∑ n ∈ Finset.Ico n₀ (n₀ + N), ((d (n + r) : ℤ) - d n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦ by
            have := hd_mono n (n + r) (Nat.le_add_right n r); omega
  have hcard_leR :
      (S.card : ℝ) ≤ ∑ j ∈ Finset.range r, ((d (n₀ + N + j) : ℝ) - d (n₀ + j)) := by
    exact_mod_cast hcard_le.trans_eq (sum_Ico_shift_sub (fun m ↦ (d m : ℤ)) n₀ N r)
  have hterm : ∀ j ∈ Finset.range r,
      (d (n₀ + N + j) : ℝ) - (d (n₀ + j) : ℝ) < (N : ℝ) * α / (q : ℝ) ^ lam + 1 := fun j _ ↦ by
    have hupper : (d (n₀ + N + j) : ℝ) ≤ F (n₀ + N + j) := by
      rw [hd_eq]; exact Nat.floor_le (by dsimp [F]; positivity)
    have hlower : F (n₀ + j) < (d (n₀ + j) : ℝ) + 1 := by
      rw [hd_eq]; exact Nat.lt_floor_add_one _
    have hdiff : F (n₀ + N + j) - F (n₀ + j) = (N : ℝ) * α / (q : ℝ) ^ lam := by
      dsimp [F]; push_cast; ring
    linarith
  calc (S.card : ℝ) ≤ ∑ j ∈ Finset.range r, ((d (n₀ + N + j) : ℝ) - d (n₀ + j)) := hcard_leR
    _ < ∑ _j ∈ Finset.range r, ((N : ℝ) * α / (q : ℝ) ^ lam + 1) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
    _ = (r : ℝ) * ((N : ℝ) * α / (q : ℝ) ^ lam + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

section Gelfond

open CircleMethod
  (stdExp stdExp_def stdExp_zero stdExp_add stdExp_nat_mul stdExp_intCast norm_stdExp)

/-! ### Gelfond's Exponent and Single-Digit Exponential Sum Bound -/

/-- Gelfond's savings exponent for the distribution of base-`q` digit sums modulo `b`:
$$\lambda(q, b) = \frac{1}{2 \log q} \log\!\left(q \cdot
  \frac{\sin(\pi / (2 b))}{\sin(\pi / (2 b q))}\right).$$ -/
noncomputable def gelfondLambda (q b : ℕ) : ℝ :=
  Real.log ((q : ℝ) * Real.sin (Real.pi / (2 * b)) / Real.sin (Real.pi / (2 * b * q))) /
    (2 * Real.log q)

/-- Definitional equation for `PaperLib.NumberTheory.Analytic.gelfondLambda`. -/
theorem gelfondLambda_def (q b : ℕ) :
    gelfondLambda q b =
      Real.log ((q : ℝ) * Real.sin (Real.pi / (2 * b)) / Real.sin (Real.pi / (2 * b * q))) /
        (2 * Real.log q) := by rfl

private lemma sin_pi_div_pos {c : ℝ} (hc : 2 ≤ c) : 0 < Real.sin (Real.pi / c) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])

private lemma sin_nat_mul_lt_mul_sin {q : ℕ} (hq : 2 ≤ q) {θ : ℝ}
    (hθ0 : 0 < θ) (hqθ : (q : ℝ) * θ ≤ Real.pi / 2) :
    Real.sin ((q : ℝ) * θ) < (q : ℝ) * Real.sin θ := by
  have hcos_lt : Real.cos θ < 1 := by
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by nlinarith [Real.pi_pos])
    refine lt_of_le_of_ne (Real.cos_le_one θ) fun h ↦ by nlinarith [Real.sin_sq_add_cos_sq θ]
  induction q, hq using Nat.le_induction with
  | base =>
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have h2 : Real.sin ((2 : ℕ) * θ) = 2 * Real.sin θ * Real.cos θ := by
      push_cast; exact Real.sin_two_mul θ
    rw [h2]; push_cast; nlinarith
  | succ k hk ih =>
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hkθ_le : (k : ℝ) * θ ≤ Real.pi / 2 := by push_cast at hqθ; nlinarith
    have hsin_k : 0 < Real.sin ((k : ℝ) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin_θ : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by nlinarith [Real.pi_pos])
    rw [show ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    push_cast; nlinarith [ih hkθ_le, Real.cos_le_one ((k : ℝ) * θ)]

/-- For `q ≥ 2` and `b ≥ 2`, Gelfond's exponent satisfies `1 / 2 < gelfondLambda q b`. -/
theorem half_lt_gelfondLambda {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) :
    1 / 2 < gelfondLambda q b := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hpos1 : 0 < Real.pi / (2 * (b : ℝ) * q) := by positivity [Real.pi_pos]
  have hlt : Real.pi / (2 * (b : ℝ) * q) < Real.pi / (2 * (b : ℝ)) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by nlinarith)
  have hle : Real.pi / (2 * (b : ℝ)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hsin_lt : Real.sin (Real.pi / (2 * (b : ℝ) * q)) < Real.sin (Real.pi / (2 * (b : ℝ))) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hle⟩ hlt
  have harg : (q : ℝ) < (q : ℝ) * Real.sin (Real.pi / (2 * (b : ℝ))) /
      Real.sin (Real.pi / (2 * (b : ℝ) * q)) := by
    rw [mul_div_assoc]
    exact lt_mul_of_one_lt_right (by linarith)
      ((one_lt_div (sin_pi_div_pos (by nlinarith))).mpr hsin_lt)
  rw [gelfondLambda_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.log_lt_log (by linarith) harg]

/-- For `q ≥ 2` and `b ≥ 2`, Gelfond's exponent is strictly positive. -/
theorem gelfondLambda_pos {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) :
    0 < gelfondLambda q b := by
  linarith [half_lt_gelfondLambda hq hb]

/-- For `q ≥ 2` and `b ≥ 2`, Gelfond's exponent is strictly less than `1`. -/
theorem gelfondLambda_lt_one {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) :
    gelfondLambda q b < 1 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  set θ : ℝ := Real.pi / (2 * (b : ℝ) * q)
  have hqθ_eq : (q : ℝ) * θ = Real.pi / (2 * (b : ℝ)) := by dsimp [θ]; field_simp
  have hqθ_le : (q : ℝ) * θ ≤ Real.pi / 2 := by
    rw [hqθ_eq]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hsin_lt : Real.sin (Real.pi / (2 * (b : ℝ))) < (q : ℝ) * Real.sin θ := by
    rw [← hqθ_eq]; exact sin_nat_mul_lt_mul_sin hq (by positivity [Real.pi_pos]) hqθ_le
  have hsin_pos : 0 < Real.sin θ := sin_pi_div_pos (by nlinarith)
  have hsin_num : 0 < Real.sin (Real.pi / (2 * (b : ℝ))) := sin_pi_div_pos (by linarith)
  have harg_lt : (q : ℝ) * Real.sin (Real.pi / (2 * (b : ℝ))) / Real.sin θ < (q : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hsin_pos]; nlinarith
  have hsq : Real.log ((q : ℝ) ^ 2) = 2 * Real.log q := by rw [Real.log_pow]; push_cast; rfl
  rw [gelfondLambda_def, div_lt_one (by positivity), ← hsq]
  exact Real.log_lt_log (by positivity) harg_lt

private lemma norm_stdExp_sub_one (x : ℝ) :
    ‖stdExp x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hmul : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hre : (stdExp x - 1).re = Real.cos (2 * Real.pi * x) - 1 := by
    rw [stdExp_def, hmul, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
  have him : (stdExp x - 1).im = Real.sin (2 * Real.pi * x) := by
    rw [stdExp_def, hmul, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  have hsq : ‖stdExp x - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x), sq_abs (Real.sin (Real.pi * x))]
  have h1 : 0 ≤ ‖stdExp x - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * x)| := by positivity
  nlinarith [sq_nonneg (‖stdExp x - 1‖ - 2 * |Real.sin (Real.pi * x)|)]

private lemma abs_sin_pi_mul_nat_eq_distInt (k : ℕ) (x : ℝ) :
    |Real.sin (Real.pi * (k : ℝ) * x)| = |Real.sin (Real.pi * (k : ℝ) * Real.distInt x)| := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  set u : ℝ := x - m
  have hsplit : Real.pi * (k : ℝ) * x =
      Real.pi * (k : ℝ) * u + (((k : ℤ) * m : ℤ) : ℝ) * Real.pi := by
    have : x = u + (m : ℝ) := by simp [u]
    rw [this]; push_cast; ring
  rw [hsplit, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, hm]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, mul_neg, Real.sin_neg, abs_neg]

private lemma abs_sin_pi_eq_sin_distInt (x : ℝ) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * Real.distInt x) := by
  have h := abs_sin_pi_mul_nat_eq_distInt 1 x
  simp only [Nat.cast_one, mul_one] at h
  rw [h, abs_of_nonneg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (Real.distInt_nonneg x))
    (by nlinarith [Real.pi_pos, Real.distInt_le_half x])

/-- Exact formula for the modulus of a complete base-`q` digit exponential sum when `x ∉ ℤ`. -/
theorem norm_sum_range_stdExp_eq_div_sin {q : ℕ} {x : ℝ} (hx : Real.distInt x ≠ 0) :
    ‖∑ d ∈ Finset.range q, stdExp ((d : ℝ) * x)‖ =
      |Real.sin (Real.pi * (q : ℝ) * Real.distInt x)| / Real.sin (Real.pi * Real.distInt x) := by
  have hdist_pos : 0 < Real.distInt x := lt_of_le_of_ne (Real.distInt_nonneg x) hx.symm
  have hsin_pos : 0 < Real.sin (Real.pi * Real.distInt x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hdist_pos)
      (by nlinarith [Real.pi_pos, Real.distInt_le_half x])
  have hgeom : (∑ d ∈ Finset.range q, stdExp ((d : ℝ) * x)) * (stdExp x - 1) =
      stdExp ((q : ℝ) * x) - 1 := by
    rw [Finset.sum_congr rfl fun d _ ↦ stdExp_nat_mul d x, geom_sum_mul, ← stdExp_nat_mul q x]
  have hnorm := congrArg norm hgeom
  rw [norm_mul, norm_stdExp_sub_one x, norm_stdExp_sub_one ((q : ℝ) * x),
    abs_sin_pi_eq_sin_distInt x, show Real.pi * ((q : ℝ) * x) = Real.pi * (q : ℝ) * x by ring,
    abs_sin_pi_mul_nat_eq_distInt q x] at hnorm
  rw [eq_div_iff hsin_pos.ne']; linarith

private lemma nat_mul_cos_mul_sin_le {q : ℕ} (hq : 1 ≤ q) {y : ℝ}
    (hy0 : 0 ≤ y) (hqy : (q : ℝ) * y ≤ Real.pi / 2) :
    (q : ℝ) * Real.cos ((q : ℝ) * y) * Real.sin y ≤ Real.sin ((q : ℝ) * y) * Real.cos y := by
  induction q, hq using Nat.le_induction with
  | base => simp [mul_comm]
  | succ k hk ih =>
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hky_le : (k : ℝ) * y ≤ Real.pi / 2 := by push_cast at hqy; nlinarith
    have hcos_y : 0 ≤ Real.cos y :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith⟩
    have hsin_ky : 0 ≤ Real.sin ((k : ℝ) * y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show ((k + 1 : ℕ) : ℝ) * y = (k : ℝ) * y + y by push_cast; ring, Real.sin_add, Real.cos_add]
    have hstep :
        (Real.sin ((k : ℝ) * y) * Real.cos y + Real.cos ((k : ℝ) * y) * Real.sin y) *
          Real.cos y -
        ((k + 1 : ℕ) : ℝ) *
          (Real.cos ((k : ℝ) * y) * Real.cos y - Real.sin ((k : ℝ) * y) * Real.sin y) *
          Real.sin y =
        Real.cos y * (Real.sin ((k : ℝ) * y) * Real.cos y -
          (k : ℝ) * Real.cos ((k : ℝ) * y) * Real.sin y) +
        ((k + 1 : ℕ) : ℝ) * Real.sin ((k : ℝ) * y) * Real.sin y ^ 2 := by push_cast; ring
    have h1 : 0 ≤ Real.cos y * (Real.sin ((k : ℝ) * y) * Real.cos y -
        (k : ℝ) * Real.cos ((k : ℝ) * y) * Real.sin y) :=
      mul_nonneg hcos_y (sub_nonneg.mpr (ih hky_le))
    have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.sin ((k : ℝ) * y) * Real.sin y ^ 2 := by positivity
    linarith

private lemma sin_mul_div_sin_antitoneOn {q : ℕ} (hq : 2 ≤ q) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    AntitoneOn (fun y ↦ Real.sin ((q : ℝ) * y) / Real.sin y)
      (Set.Icc y₀ (Real.pi / (2 * (q : ℝ)))) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hcut_lt : Real.pi / (2 * (q : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_pos : ∀ y ∈ Set.Icc y₀ (Real.pi / (2 * (q : ℝ))), 0 < Real.sin y := fun y hy ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hderiv : ∀ y ∈ Set.Ioo y₀ (Real.pi / (2 * (q : ℝ))),
      HasDerivAt (fun t ↦ Real.sin ((q : ℝ) * t) / Real.sin t)
        (((q : ℝ) * Real.cos ((q : ℝ) * y) * Real.sin y -
          Real.sin ((q : ℝ) * y) * Real.cos y) / Real.sin y ^ 2) y := by
    intro y hy
    have hnum : HasDerivAt (fun t ↦ Real.sin ((q : ℝ) * t)) ((q : ℝ) * Real.cos ((q : ℝ) * y)) y :=
      ((Real.hasDerivAt_sin ((q : ℝ) * y)).comp y
        (by simpa using (hasDerivAt_id y).const_mul (q : ℝ))).congr_deriv (mul_comm _ _)
    exact hnum.div (Real.hasDerivAt_sin y) (hsin_pos y ⟨hy.1.le, hy.2.le⟩).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · exact ContinuousOn.div
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      Real.continuous_sin.continuousOn fun y hy ↦ (hsin_pos y hy).ne'
  · intro y hy; rw [interior_Icc] at hy
    exact (hderiv y hy).differentiableAt.differentiableWithinAt
  · intro y hy; rw [interior_Icc] at hy; rw [(hderiv y hy).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hqy : (q : ℝ) * y ≤ Real.pi / 2 := by
      have h1 := hy.2.le; rw [le_div_iff₀ (by positivity)] at h1; linarith
    linarith [nat_mul_cos_mul_sin_le (by omega : 1 ≤ q) (by linarith [hy.1]) hqy]

/-- Single-digit Gelfond exponential-sum bound: whenever `1 / (2 * b * q) ≤ Real.distInt x`,
the base-`q` digit sum is bounded by `sin (π / (2 * b)) / sin (π / (2 * b * q))`. -/
theorem norm_sum_range_stdExp_le_div_sin {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) {x : ℝ}
    (hx : 1 / (2 * (b : ℝ) * (q : ℝ)) ≤ Real.distInt x) :
    ‖∑ d ∈ Finset.range q, stdExp ((d : ℝ) * x)‖ ≤
      Real.sin (Real.pi / (2 * (b : ℝ))) / Real.sin (Real.pi / (2 * (b : ℝ) * (q : ℝ))) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [norm_sum_range_stdExp_eq_div_sin (lt_of_lt_of_le (by positivity) hx).ne']
  set y : ℝ := Real.pi * Real.distInt x
  set y₀ : ℝ := Real.pi / (2 * (b : ℝ) * (q : ℝ))
  have hy₀_le_y : y₀ ≤ y := by
    dsimp [y, y₀]
    rw [show Real.pi / (2 * (b : ℝ) * q) = Real.pi * (1 / (2 * (b : ℝ) * q)) by ring]
    exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have hy_le_half : y ≤ Real.pi / 2 := by
    dsimp [y]; nlinarith [Real.pi_pos, Real.distInt_le_half x]
  have hy₀_le_cut : y₀ ≤ Real.pi / (2 * (q : ℝ)) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith)
  have hanti := sin_mul_div_sin_antitoneOn hq (show 0 < y₀ by positivity [Real.pi_pos])
  have hqy₀ : (q : ℝ) * y₀ = Real.pi / (2 * (b : ℝ)) := by dsimp [y₀]; field_simp
  rw [show Real.pi * (q : ℝ) * Real.distInt x = (q : ℝ) * y by dsimp [y]; ring]
  rcases le_or_gt y (Real.pi / (2 * (q : ℝ))) with hy_le | hy_gt
  · have hqy_le : (q : ℝ) * y ≤ Real.pi / 2 := by
      rw [le_div_iff₀ (by positivity)] at hy_le; linarith
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity [Real.pi_pos, Real.distInt_nonneg x]) (by linarith [Real.pi_pos]))]
    have hbound := hanti ⟨le_rfl, hy₀_le_cut⟩ ⟨hy₀_le_y, hy_le⟩ hy₀_le_y
    dsimp only at hbound; rwa [hqy₀] at hbound
  · have hcut_pos : 0 < Real.pi / (2 * (q : ℝ)) := by positivity [Real.pi_pos]
    have hcut_le_half : Real.pi / (2 * (q : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    have hsin_cut_pos : 0 < Real.sin (Real.pi / (2 * (q : ℝ))) := sin_pi_div_pos (by linarith)
    have hsin_mono : Real.sin (Real.pi / (2 * (q : ℝ))) ≤ Real.sin y :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hcut_le_half⟩
        ⟨by linarith [Real.pi_pos], hy_le_half⟩ hy_gt.le
    have hstep1 : |Real.sin ((q : ℝ) * y)| / Real.sin y ≤ 1 / Real.sin (Real.pi / (2 * (q : ℝ))) :=
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
        (lt_of_lt_of_le hsin_cut_pos hsin_mono).le).trans
        (one_div_le_one_div_of_le hsin_cut_pos hsin_mono)
    have hbound := hanti ⟨le_rfl, hy₀_le_cut⟩ ⟨hy₀_le_cut, le_rfl⟩ hy₀_le_cut
    dsimp only at hbound
    rw [hqy₀, show (q : ℝ) * (Real.pi / (2 * (q : ℝ))) = Real.pi / 2 by field_simp,
      Real.sin_pi_div_two] at hbound
    exact hstep1.trans hbound

/-! ### Gelfond's Uniform Exponential Sum Bound on Intervals -/

private lemma norm_sum_Ico_stdExp_le_card (Y Z : ℕ) (g : ℕ → ℝ) :
    ‖∑ n ∈ Finset.Ico Y Z, stdExp (g n)‖ ≤ ((Z - Y : ℕ) : ℝ) := by
  calc ‖∑ n ∈ Finset.Ico Y Z, stdExp (g n)‖
      ≤ ∑ n ∈ Finset.Ico Y Z, ‖stdExp (g n)‖ := norm_sum_le _ _
    _ = ((Z - Y : ℕ) : ℝ) := by simp [norm_stdExp, Nat.card_Ico]

private lemma distInt_nat_mul_le (q : ℕ) (x : ℝ) :
    Real.distInt ((q : ℝ) * x) ≤ (q : ℝ) * Real.distInt x := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  calc Real.distInt ((q : ℝ) * x)
      ≤ |(q : ℝ) * x - (((q : ℤ) * m : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(q : ℝ) * (x - m)| := by push_cast; ring_nf
    _ = (q : ℝ) * Real.distInt x := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q), hm]

private lemma inv_le_distInt_rat_of_not_dvd {b : ℕ} (hb : 1 ≤ b) {k : ℤ}
    (hk : ¬ ((b : ℤ) ∣ k)) :
    1 / (b : ℝ) ≤ Real.distInt ((k : ℝ) / (b : ℝ)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((k : ℝ) / (b : ℝ))
  have habs_ge : (1 : ℝ) ≤ |((k - (b : ℤ) * m : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (fun h ↦ hk ⟨m, by linarith⟩)
  rw [hm, show (k : ℝ) / (b : ℝ) - (m : ℝ) = ((k - (b : ℤ) * m : ℤ) : ℝ) / (b : ℝ) by
    push_cast; field_simp, abs_div, abs_of_pos hbR]
  exact div_le_div_of_nonneg_right habs_ge hbR.le

private lemma two_digit_product_bound {q b ℓ : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime b (q - 1))
    (hℓ1 : 1 ≤ ℓ) (hℓb : ℓ < b) (t : ℝ) :
    ‖∑ d ∈ Finset.range q, stdExp ((d : ℝ) * ((ℓ : ℝ) / b + t))‖ *
      ‖∑ d ∈ Finset.range q, stdExp ((d : ℝ) * ((ℓ : ℝ) / b + (q : ℝ) * t))‖ ≤
      ((q : ℝ) ^ 2) ^ gelfondLambda q b := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set x₀ : ℝ := (ℓ : ℝ) / b + t
  set x₁ : ℝ := (ℓ : ℝ) / b + (q : ℝ) * t
  have hdiff : x₁ - (q : ℝ) * x₀ = ((-((ℓ * (q - 1) : ℕ) : ℤ) : ℤ) : ℝ) / (b : ℝ) := by
    dsimp [x₀, x₁]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
  have hndvd : ¬ ((b : ℤ) ∣ -((ℓ * (q - 1) : ℕ) : ℤ)) := by
    rw [dvd_neg]; intro hdvd
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right (Int.ofNat_dvd.mp hdvd)); omega
  have hdist_diff : 1 / (b : ℝ) ≤ Real.distInt (x₁ - (q : ℝ) * x₀) :=
    hdiff ▸ inv_le_distInt_rat_of_not_dvd (by omega) hndvd
  have htri : Real.distInt (x₁ - (q : ℝ) * x₀) ≤ Real.distInt x₁ + (q : ℝ) * Real.distInt x₀ := by
    have h1 := Real.distInt_add_le x₁ (-((q : ℝ) * x₀))
    rw [Real.distInt_neg] at h1
    have h2 := distInt_nat_mul_le q x₀
    have h3 : x₁ - (q : ℝ) * x₀ = x₁ + -((q : ℝ) * x₀) := by ring
    linarith [h3 ▸ h1]
  have htriv : ∀ u : ℝ, ‖∑ d ∈ Finset.range q, stdExp ((d : ℝ) * u)‖ ≤ (q : ℝ) := fun u ↦ by
    simpa [Nat.Ico_zero_eq_range] using norm_sum_Ico_stdExp_le_card 0 q (fun d ↦ (d : ℝ) * u)
  have hsin1 : 0 < Real.sin (Real.pi / (2 * (b : ℝ))) := sin_pi_div_pos (by linarith)
  have hsin2 : 0 < Real.sin (Real.pi / (2 * (b : ℝ) * q)) := sin_pi_div_pos (by nlinarith)
  have hM : ((q : ℝ) ^ 2) ^ gelfondLambda q b =
      (q : ℝ) * (Real.sin (Real.pi / (2 * (b : ℝ))) / Real.sin (Real.pi / (2 * (b : ℝ) * q))) := by
    have hlogq : Real.log q ≠ 0 := (Real.log_pos (by linarith)).ne'
    set M := (q : ℝ) * Real.sin (Real.pi / (2 * (b : ℝ))) / Real.sin (Real.pi / (2 * (b : ℝ) * q))
    rw [Real.rpow_def_of_pos (by positivity : 0 < (q : ℝ) ^ 2), Real.log_pow, gelfondLambda_def,
      show ((2 : ℕ) : ℝ) * Real.log q * (Real.log M / (2 * Real.log q)) = Real.log M by
        push_cast; field_simp,
      Real.exp_log (by positivity)]; dsimp only [M]; ring
  rw [hM]
  by_cases hcase : 1 / (2 * (b : ℝ) * (q : ℝ)) ≤ Real.distInt x₀
  · rw [mul_comm (q : ℝ)]
    exact mul_le_mul (norm_sum_range_stdExp_le_div_sin hq hb hcase) (htriv x₁)
      (norm_nonneg _) (by positivity)
  · push Not at hcase
    have hq_mul : (q : ℝ) * Real.distInt x₀ < 1 / (2 * (b : ℝ)) := by
      calc (q : ℝ) * Real.distInt x₀ < (q : ℝ) * (1 / (2 * (b : ℝ) * (q : ℝ))) :=
            mul_lt_mul_of_pos_left hcase (by positivity)
        _ = 1 / (2 * (b : ℝ)) := by field_simp
    have hhalf : 1 / (2 * (b : ℝ)) ≤ Real.distInt x₁ := by
      linarith [show 1 / (b : ℝ) = 1 / (2 * (b : ℝ)) + 1 / (2 * (b : ℝ)) by ring]
    have hx₁ : 1 / (2 * (b : ℝ) * (q : ℝ)) ≤ Real.distInt x₁ :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans hhalf
    exact mul_le_mul (htriv x₀) (norm_sum_range_stdExp_le_div_sin hq hb hx₁)
      (norm_nonneg _) (by positivity)

private lemma sum_Ico_mul_factor {q b ℓ : ℕ} (hq : 2 ≤ q) (A B : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Ico (q * A) (q * B),
      stdExp ((ℓ : ℝ) / b * (Nat.digitSum q n : ℝ) + t * (n : ℝ)) =
      (∑ d ∈ Finset.range q, stdExp ((d : ℝ) * ((ℓ : ℝ) / b + t))) *
      (∑ m ∈ Finset.Ico A B,
        stdExp ((ℓ : ℝ) / b * (Nat.digitSum q m : ℝ) + ((q : ℝ) * t) * (m : ℝ))) := by
  have hq0 : 0 < q := by omega
  rw [Finset.sum_mul_sum, ← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 + q * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d, m⟩ hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp
    rw [Finset.mem_Ico]; exact ⟨by nlinarith, by have : m + 1 ≤ B := hp.2.2; nlinarith⟩
  · rintro ⟨d₁, m₁⟩ hp₁ ⟨d₂, m₂⟩ hp₂ heq
    rw [Finset.mem_product, Finset.mem_range] at hp₁ hp₂; dsimp only at heq
    have h1 : (d₁ + q * m₁) / q = m₁ := by
      rw [Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hp₁.1, zero_add]
    have h2 : (d₂ + q * m₂) / q = m₂ := by
      rw [Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hp₂.1, zero_add]
    have hm : m₁ = m₂ := by rw [← h1, heq, h2]
    subst hm; exact Prod.ext (by omega) rfl
  · intro n hn; rw [Finset.mem_Ico] at hn
    refine ⟨(n % q, n / q), ?_, Nat.mod_add_div n q⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    exact ⟨Nat.mod_lt n hq0, (Nat.le_div_iff_mul_le hq0).mpr (by linarith),
      (Nat.div_lt_iff_lt_mul hq0).mpr (by linarith)⟩
  · rintro ⟨d, m⟩ hp; rw [Finset.mem_product, Finset.mem_range] at hp
    rw [digitSum_add_mul hq hp.1, ← stdExp_add]; congr 1; push_cast; ring

private lemma norm_sum_Ico_digitSum_stdExp_le_strong {q b ℓ : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime b (q - 1))
    (hℓ1 : 1 ≤ ℓ) (hℓb : ℓ < b) :
    ∀ L : ℕ, 1 ≤ L → ∀ Y Z : ℕ, Z - Y = L → ∀ t : ℝ,
      ‖∑ n ∈ Finset.Ico Y Z, stdExp ((ℓ : ℝ) / b * (Nat.digitSum q n : ℝ) + t * (n : ℝ))‖ ≤
        4 * (q : ℝ) ^ 2 * (L : ℝ) ^ gelfondLambda q b - 2 * (q : ℝ) ^ 2 := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro hL1 Y Z hL t
    set Q : ℕ := q ^ 2
    have hQ : 4 ≤ Q := by dsimp [Q]; nlinarith
    have hQR : (Q : ℝ) = (q : ℝ) ^ 2 := by dsimp [Q]; push_cast; rfl
    have hlam_pos : 0 < gelfondLambda q b := gelfondLambda_pos hq hb
    have hQlam : (2 : ℝ) ≤ (Q : ℝ) ^ gelfondLambda q b := by
      have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
      calc (2 : ℝ) ≤ (q : ℝ) := hqR
        _ = ((q : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul (by linarith)]; norm_num
        _ = (Q : ℝ) ^ (1 / 2 : ℝ) := by rw [hQR]
        _ ≤ (Q : ℝ) ^ gelfondLambda q b :=
            Real.rpow_le_rpow_of_exponent_le (by rw [hQR]; nlinarith)
              (half_lt_gelfondLambda hq hb).le
    by_cases hsmall : L ≤ 2 * Q
    · have htriv := norm_sum_Ico_stdExp_le_card Y Z
        (fun n ↦ (ℓ : ℝ) / b * (Nat.digitSum q n : ℝ) + t * (n : ℝ))
      rw [hL] at htriv
      have hLpow : (1 : ℝ) ≤ (L : ℝ) ^ gelfondLambda q b :=
        Real.one_le_rpow (by exact_mod_cast hL1) hlam_pos.le
      have hsmallR : (L : ℝ) ≤ 2 * (q : ℝ) ^ 2 := by
        simpa [hQR] using (Nat.cast_le (α := ℝ).mpr hsmall)
      nlinarith
    · push Not at hsmall
      set Y₂ : ℕ := (Y + Q - 1) / Q
      set Z₂ : ℕ := Z / Q
      have hY_le : Y ≤ Q * Y₂ := by
        have := Nat.div_add_mod (Y + Q - 1) Q
        have := Nat.mod_lt (Y + Q - 1) (by omega : 0 < Q); dsimp [Y₂]; omega
      have hY_gap : Q * Y₂ - Y ≤ Q := by
        have := Nat.div_add_mod (Y + Q - 1) Q; dsimp [Y₂]; omega
      have hZ_le : Q * Z₂ ≤ Z := Nat.mul_div_le Z Q
      have hZ_gap : Z - Q * Z₂ ≤ Q := by
        have := Nat.div_add_mod Z Q; have := Nat.mod_lt Z (by omega : 0 < Q); dsimp [Z₂]; omega
      have hYZ₂ : Q * Y₂ < Q * Z₂ := by omega
      have hY₂Z₂ : Y₂ < Z₂ := Nat.lt_of_mul_lt_mul_left hYZ₂
      set L₂ : ℕ := Z₂ - Y₂
      have hQL₂_le : Q * L₂ ≤ L := by rw [Nat.mul_sub_left_distrib]; omega
      have hL₂_lt : L₂ < L :=
        lt_of_lt_of_le (lt_mul_of_one_lt_left (by omega) (by omega)) hQL₂_le
      let g : ℕ → ℝ := fun n ↦ (ℓ : ℝ) / b * (Nat.digitSum q n : ℝ) + t * (n : ℝ)
      let f : ℕ → ℂ := fun n ↦ stdExp (g n)
      have hsplit : ∑ n ∈ Finset.Ico Y Z, f n =
          ∑ n ∈ Finset.Ico Y (Q * Y₂), f n + ∑ n ∈ Finset.Ico (Q * Y₂) (Q * Z₂), f n +
            ∑ n ∈ Finset.Ico (Q * Z₂) Z, f n := by
        rw [Finset.sum_Ico_consecutive f hY_le hYZ₂.le,
          Finset.sum_Ico_consecutive f (hY_le.trans hYZ₂.le) hZ_le]
      have hleft : ‖∑ n ∈ Finset.Ico Y (Q * Y₂), f n‖ ≤ (Q : ℝ) :=
        (norm_sum_Ico_stdExp_le_card Y (Q * Y₂) g).trans (Nat.cast_le.mpr hY_gap)
      have hright : ‖∑ n ∈ Finset.Ico (Q * Z₂) Z, f n‖ ≤ (Q : ℝ) :=
        (norm_sum_Ico_stdExp_le_card (Q * Z₂) Z g).trans (Nat.cast_le.mpr hZ_gap)
      have hmid_ih := ih L₂ hL₂_lt (by omega) Y₂ Z₂ rfl ((q : ℝ) ^ 2 * t)
      have hfac : ∑ n ∈ Finset.Ico (Q * Y₂) (Q * Z₂), f n =
          (∑ d₀ ∈ Finset.range q, stdExp ((d₀ : ℝ) * ((ℓ : ℝ) / b + t))) *
          (∑ d₁ ∈ Finset.range q, stdExp ((d₁ : ℝ) * ((ℓ : ℝ) / b + (q : ℝ) * t))) *
          (∑ m ∈ Finset.Ico Y₂ Z₂,
            stdExp ((ℓ : ℝ) / b * (Nat.digitSum q m : ℝ) + ((q : ℝ) ^ 2 * t) * (m : ℝ))) := by
        dsimp [f, g, Q]
        rw [show q ^ 2 * Y₂ = q * (q * Y₂) by ring, show q ^ 2 * Z₂ = q * (q * Z₂) by ring,
          sum_Ico_mul_factor hq (q * Y₂) (q * Z₂) t, sum_Ico_mul_factor hq Y₂ Z₂ ((q : ℝ) * t),
          ← mul_assoc]
        congr 2
        funext m
        exact congrArg stdExp (by ring)
      have hmid : ‖∑ n ∈ Finset.Ico (Q * Y₂) (Q * Z₂), f n‖ ≤ (Q : ℝ) ^ gelfondLambda q b *
          (4 * (q : ℝ) ^ 2 * (L₂ : ℝ) ^ gelfondLambda q b - 2 * (q : ℝ) ^ 2) := by
        rw [hfac, norm_mul, norm_mul]
        have h2d := two_digit_product_bound hq hb hcop hℓ1 hℓb t
        rw [← hQR] at h2d
        exact mul_le_mul h2d hmid_ih (norm_nonneg _) (by positivity)
      have hpow_mul : (Q : ℝ) ^ gelfondLambda q b * (L₂ : ℝ) ^ gelfondLambda q b ≤
          (L : ℝ) ^ gelfondLambda q b := by
        rw [← Real.mul_rpow (Nat.cast_nonneg Q) (Nat.cast_nonneg L₂)]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQL₂_le) hlam_pos.le
      have htri_all : ‖∑ n ∈ Finset.Ico Y Z, f n‖ ≤ (Q : ℝ) + (Q : ℝ) ^ gelfondLambda q b *
          (4 * (q : ℝ) ^ 2 * (L₂ : ℝ) ^ gelfondLambda q b - 2 * (q : ℝ) ^ 2) + (Q : ℝ) := by
        rw [hsplit]
        linarith [norm_add_le
          (∑ n ∈ Finset.Ico Y (Q * Y₂), f n + ∑ n ∈ Finset.Ico (Q * Y₂) (Q * Z₂), f n)
          (∑ n ∈ Finset.Ico (Q * Z₂) Z, f n),
          norm_add_le (∑ n ∈ Finset.Ico Y (Q * Y₂), f n) (∑ n ∈ Finset.Ico (Q * Y₂) (Q * Z₂), f n)]
      calc ‖∑ n ∈ Finset.Ico Y Z, f n‖
          ≤ 4 * (q : ℝ) ^ 2 * ((Q : ℝ) ^ gelfondLambda q b * (L₂ : ℝ) ^ gelfondLambda q b) +
              2 * (q : ℝ) ^ 2 * (1 - (Q : ℝ) ^ gelfondLambda q b) := by
            linarith [show (Q : ℝ) + (Q : ℝ) ^ gelfondLambda q b *
              (4 * (q : ℝ) ^ 2 * (L₂ : ℝ) ^ gelfondLambda q b - 2 * (q : ℝ) ^ 2) + (Q : ℝ) =
              4 * (q : ℝ) ^ 2 * ((Q : ℝ) ^ gelfondLambda q b * (L₂ : ℝ) ^ gelfondLambda q b) +
                2 * (q : ℝ) ^ 2 * (1 - (Q : ℝ) ^ gelfondLambda q b) by rw [hQR]; ring]
        _ ≤ 4 * (q : ℝ) ^ 2 * (L : ℝ) ^ gelfondLambda q b + 2 * (q : ℝ) ^ 2 * (1 - 2) := by gcongr
        _ = 4 * (q : ℝ) ^ 2 * (L : ℝ) ^ gelfondLambda q b - 2 * (q : ℝ) ^ 2 := by ring

/-- Gelfond's uniform exponential-sum bound on arbitrary integer intervals `[Y, Z)`: for `q ≥ 2`,
`b ≥ 2`, `Nat.Coprime b (q - 1)`, `1 ≤ ℓ < b`, `Y < Z`, and any `t : ℝ`, the exponential sum is
bounded by `4 * q ^ 2 * (Z - Y) ^ gelfondLambda q b`. -/
theorem norm_sum_Ico_digitSum_stdExp_le {q b ℓ : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime b (q - 1))
    (hℓ1 : 1 ≤ ℓ) (hℓb : ℓ < b) {Y Z : ℕ} (hYZ : Y < Z) (t : ℝ) :
    ‖∑ n ∈ Finset.Ico Y Z, stdExp ((ℓ : ℝ) / b * (Nat.digitSum q n : ℝ) + t * (n : ℝ))‖ ≤
      4 * (q : ℝ) ^ 2 * ((Z - Y : ℕ) : ℝ) ^ gelfondLambda q b := by
  have h := norm_sum_Ico_digitSum_stdExp_le_strong hq hb hcop hℓ1 hℓb (Z - Y) (by omega) Y Z rfl t
  have hq2 : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 2 := by positivity
  linarith

/-! ### Gelfond's Equidistribution Theorem in Arithmetic Progressions -/

private lemma sum_range_stdExp_int_div (d : ℕ) (hd : 1 ≤ d) (u : ℤ) :
    ∑ ℓ ∈ Finset.range d, stdExp (((ℓ : ℝ) * (u : ℝ)) / (d : ℝ)) =
      if (d : ℤ) ∣ u then (d : ℂ) else 0 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  by_cases h : (d : ℤ) ∣ u
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    obtain ⟨k, rfl⟩ := h
    rw [Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [show ((ℓ : ℝ) * (((d : ℤ) * k : ℤ) : ℝ)) / (d : ℝ) = (((ℓ : ℤ) * k : ℤ) : ℝ) by
        push_cast; field_simp, stdExp_intCast]]
    simp
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h]
    have hne : stdExp ((u : ℝ) / (d : ℝ)) ≠ 1 := by
      intro heq
      have h0 : ‖stdExp ((u : ℝ) / (d : ℝ)) - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      rw [norm_stdExp_sub_one, abs_sin_pi_eq_sin_distInt] at h0
      have hdist := inv_le_distInt_rat_of_not_dvd hd h
      have hpos : 0 < Real.sin (Real.pi * Real.distInt ((u : ℝ) / (d : ℝ))) :=
        Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (lt_of_lt_of_le (by positivity) hdist))
          (by nlinarith [Real.pi_pos, Real.distInt_le_half ((u : ℝ) / (d : ℝ))])
      linarith
    have hsum : ∑ ℓ ∈ Finset.range d, stdExp (((ℓ : ℝ) * (u : ℝ)) / (d : ℝ)) =
        ∑ ℓ ∈ Finset.range d, (stdExp ((u : ℝ) / (d : ℝ))) ^ ℓ :=
      Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [← stdExp_nat_mul ℓ ((u : ℝ) / (d : ℝ)), show (ℓ : ℝ) * ((u : ℝ) / (d : ℝ)) =
          (ℓ : ℝ) * (u : ℝ) / (d : ℝ) by ring]
    rw [hsum, geom_sum_eq hne, ← stdExp_nat_mul d ((u : ℝ) / (d : ℝ)),
      mul_div_cancel₀ _ hdR.ne', stdExp_intCast, sub_self, zero_div]

private lemma digitSum_mod_eq_natMod_iff {q b : ℕ} (hb : 1 ≤ b) (n : ℕ) (a : ℤ) :
    Nat.digitSum q n % b = Int.natMod a b ↔ (b : ℤ) ∣ (Nat.digitSum q n : ℤ) - a := by
  have hbZ : (0 : ℤ) < b := by omega
  have hnm : (Int.natMod a b : ℤ) = a % (b : ℤ) := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg a hbZ.ne')]
  constructor
  · intro h
    have hZ : ((Nat.digitSum q n % b : ℕ) : ℤ) = (Int.natMod a b : ℤ) := by exact_mod_cast h
    rw [Int.natCast_emod, hnm] at hZ; exact Int.modEq_iff_dvd.mp hZ.symm
  · intro h
    have hmod : (Nat.digitSum q n : ℤ) % (b : ℤ) = a % (b : ℤ) := (Int.modEq_iff_dvd.mpr h).symm
    rw [← Int.natCast_emod, ← hnm] at hmod; exact Int.ofNat.inj hmod

private lemma abs_card_Ico_filter_modEq_sub_le {m Y Z : ℕ} (hm : 1 ≤ m) (hYZ : Y ≤ Z) (r : ℤ) :
    |(((Finset.Ico Y Z).filter fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (m : ℤ)]).card : ℝ) -
      ((Z - Y : ℕ) : ℝ) / (m : ℝ)| ≤ 1 := by
  have hm0 : 0 < m := by omega
  have hmZ : (0 : ℤ) < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set L : ℕ := Z - Y
  set r₀ : ℕ := Int.natMod (r - (Y : ℤ)) m
  have hr₀_eq : (r₀ : ℤ) = (r - (Y : ℤ)) % (m : ℤ) := by
    dsimp [r₀]; rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')]
  have hr₀_lt : r₀ < m := by have := Int.emod_lt_of_pos (r - (Y : ℤ)) hmZ; omega
  have hshift : ((Finset.Ico Y Z).filter fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (m : ℤ)]).card =
      ((Finset.range L).filter fun k : ℕ ↦ k % m = r₀).card := by
    refine Finset.card_bij (fun n _ ↦ n - Y) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn; rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      exact_mod_cast (show (((n - Y) % m : ℕ) : ℤ) = (r₀ : ℤ) by
        rw [Int.natCast_emod, Int.ofNat_sub hn.1.1, hr₀_eq]; exact hn.2.sub_right (Y : ℤ))
    · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨Y + k, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]; refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h2 : (k : ℤ) ≡ r - (Y : ℤ) [ZMOD (m : ℤ)] := by
        change (k : ℤ) % (m : ℤ) = (r - (Y : ℤ)) % (m : ℤ); rw [← hr₀_eq, ← hk.2, Int.natCast_emod]
      simpa [Nat.cast_add] using h2.add_left (Y : ℤ)
  set c : ℕ := if r₀ < L % m then L / m + 1 else L / m
  have hcard : ((Finset.range L).filter fun k : ℕ ↦ k % m = r₀).card = c := by
    symm; rw [← Finset.card_range c]
    refine Finset.card_bij (fun j _ ↦ m * j + r₀) ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]
      have hdiv := Nat.div_add_mod L m
      refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]⟩
      dsimp [c] at hj; split_ifs at hj with hlt
      · have := Nat.mul_le_mul_left m (show j ≤ L / m by omega); omega
      · have := Nat.mul_le_mul_left m (show j + 1 ≤ L / m by omega)
        rw [Nat.mul_succ] at this; omega
    · intro j₁ _ j₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k / m, ?_, by rw [← hk.2, Nat.div_add_mod]⟩
      rw [Finset.mem_range]
      have hdivL := Nat.div_add_mod L m; have hdivk := Nat.div_add_mod k m
      dsimp [c]; split_ifs with hlt
      · by_contra hge
        have := Nat.mul_le_mul_left m (show L / m + 1 ≤ k / m by omega)
        rw [Nat.mul_succ] at this; have := Nat.mod_lt L hm0; omega
      · by_contra hge; have := Nat.mul_le_mul_left m (show L / m ≤ k / m by omega); omega
  rw [hshift, hcard]
  have hc_lo : ((L / m : ℕ) : ℝ) ≤ (c : ℝ) :=
    Nat.cast_le.mpr (by dsimp [c]; split_ifs <;> omega)
  have hc_hi : (c : ℝ) ≤ ((L / m : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show c ≤ L / m + 1 by dsimp [c]; split_ifs <;> omega)
  have hq_lo : ((L / m : ℕ) : ℝ) ≤ (L : ℝ) / (m : ℝ) :=
    (le_div_iff₀ hmR).mpr (by exact_mod_cast Nat.div_mul_le_self L m)
  have hq_hi : (L : ℝ) / (m : ℝ) < ((L / m : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hmR).mpr (by
      exact_mod_cast (show L < (L / m + 1) * m by
        have := Nat.div_add_mod L m; have := Nat.mod_lt L hm0; nlinarith))
  rw [abs_le]; constructor <;> linarith

/-- Gelfond's 1968 equidistribution theorem on an integer interval `[Y, Z)`: for `q ≥ 2`, `b ≥ 2`,
`Nat.Coprime b (q - 1)`, any `a r : ℤ`, `m ≥ 1`, and `Y < Z`, the count of `n ∈ [Y, Z)` with
`digitSum q n % b = Int.natMod a b` and `n ≡ r [ZMOD m]` differs from `(Z - Y) / (b * m)` by at
most `(4 * q ^ 2 + 1) * (Z - Y) ^ gelfondLambda q b`. -/
theorem abs_card_Ico_digitSum_progression_sub_le {q b m Y Z : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime b (q - 1))
    (hm : 1 ≤ m) (hYZ : Y < Z) (a r : ℤ) :
    |(((Finset.Ico Y Z).filter fun n : ℕ ↦
        Nat.digitSum q n % b = Int.natMod a b ∧ (n : ℤ) ≡ r [ZMOD (m : ℤ)]).card : ℝ) -
        ((Z - Y : ℕ) : ℝ) / ((b : ℝ) * m)| ≤
      (4 * (q : ℝ) ^ 2 + 1) * ((Z - Y : ℕ) : ℝ) ^ gelfondLambda q b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S := (Finset.Ico Y Z).filter fun n : ℕ ↦
    Nat.digitSum q n % b = Int.natMod a b ∧ (n : ℤ) ≡ r [ZMOD (m : ℤ)]
  let A := (Finset.Ico Y Z).filter fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (m : ℤ)]
  let φ : ℕ → ℕ → ℂ := fun ℓ k ↦
    stdExp (-((ℓ : ℝ) * (a : ℝ) / (b : ℝ)) - (k : ℝ) * (r : ℝ) / (m : ℝ))
  let ψ : ℕ → ℕ → ℕ → ℂ := fun ℓ k n ↦
    stdExp ((ℓ : ℝ) / (b : ℝ) * (Nat.digitSum q n : ℝ) + ((k : ℝ) / (m : ℝ)) * (n : ℝ))
  let E : ℂ := ((b : ℂ) * (m : ℂ))⁻¹ *
    ∑ ℓ ∈ Finset.Ico 1 b, ∑ k ∈ Finset.range m, φ ℓ k * ∑ n ∈ Finset.Ico Y Z, ψ ℓ k n
  have hmod_m : ∀ n : ℕ, (m : ℤ) ∣ (n : ℤ) - r ↔ (n : ℤ) ≡ r [ZMOD (m : ℤ)] := fun n ↦ by
    rw [← dvd_neg, neg_sub]; exact Int.modEq_iff_dvd.symm
  have hdecomp : (S.card : ℂ) = (A.card : ℂ) / (b : ℂ) + E := by
    let T : ℕ → ℂ := fun n ↦
      (∑ ℓ ∈ Finset.range b,
        stdExp (((ℓ : ℝ) * (((Nat.digitSum q n : ℤ) - a : ℤ) : ℝ)) / (b : ℝ))) *
      (∑ k ∈ Finset.range m, stdExp (((k : ℝ) * (((n : ℤ) - r : ℤ) : ℝ)) / (m : ℝ)))
    have hstep1 : ((b : ℂ) * (m : ℂ)) * (S.card : ℂ) = ∑ n ∈ Finset.Ico Y Z, T n := by
      have hterm : ∀ n ∈ Finset.Ico Y Z, T n =
          if Nat.digitSum q n % b = Int.natMod a b ∧ (n : ℤ) ≡ r [ZMOD (m : ℤ)] then
            (b : ℂ) * (m : ℂ)
          else 0 := fun n _ ↦ by
        dsimp only [T]
        rw [sum_range_stdExp_int_div b (by omega), sum_range_stdExp_int_div m hm]
        have h1 := (digitSum_mod_eq_natMod_iff (q := q) (by omega : 1 ≤ b) n a).symm
        have h2 := hmod_m n
        by_cases hp : Nat.digitSum q n % b = Int.natMod a b <;>
          by_cases hq' : (n : ℤ) ≡ r [ZMOD (m : ℤ)] <;> simp [h1, h2, hp, hq']
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit_b : ∑ n ∈ Finset.Ico Y Z, T n = (m : ℂ) * (A.card : ℂ) +
        ∑ ℓ ∈ Finset.Ico 1 b, ∑ k ∈ Finset.range m, φ ℓ k * ∑ n ∈ Finset.Ico Y Z, ψ ℓ k n := by
      have hterm0 : ∀ n ∈ Finset.Ico Y Z, T n =
          (if (n : ℤ) ≡ r [ZMOD (m : ℤ)] then (m : ℂ) else 0) +
            ∑ ℓ ∈ Finset.Ico 1 b, ∑ k ∈ Finset.range m, φ ℓ k * ψ ℓ k n := fun n _ ↦ by
        dsimp only [T]
        rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ b)]
        simp only [Nat.Ico_zero_eq_range, Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div,
          stdExp_zero, add_mul, one_mul]
        congr 1
        · rw [sum_range_stdExp_int_div m hm]; simp [hmod_m n]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [φ, ψ]; rw [← stdExp_add, ← stdExp_add]; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hterm0, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    have hdiv := congrArg (fun z : ℂ ↦ ((b : ℂ) * (m : ℂ))⁻¹ * z) (hstep1.trans hsplit_b)
    dsimp only [E]
    have hlhs : ((b : ℂ) * (m : ℂ))⁻¹ * (((b : ℂ) * (m : ℂ)) * (S.card : ℂ)) = (S.card : ℂ) := by
      field_simp
    have hrhs1 : ((b : ℂ) * (m : ℂ))⁻¹ * ((m : ℂ) * (A.card : ℂ)) = (A.card : ℂ) / (b : ℂ) := by
      field_simp
    rwa [hlhs, mul_add, hrhs1] at hdiv
  have hE_bound : ‖E‖ ≤ 4 * (q : ℝ) ^ 2 * ((Z - Y : ℕ) : ℝ) ^ gelfondLambda q b := by
    dsimp only [E]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    set B : ℝ := 4 * (q : ℝ) ^ 2 * ((Z - Y : ℕ) : ℝ) ^ gelfondLambda q b
    have hsum_le :
        ‖∑ ℓ ∈ Finset.Ico 1 b, ∑ k ∈ Finset.range m, φ ℓ k * ∑ n ∈ Finset.Ico Y Z, ψ ℓ k n‖ ≤
        ((b - 1 : ℕ) : ℝ) * (m : ℝ) * B := by
      calc _ ≤ ∑ _ℓ ∈ Finset.Ico 1 b, ∑ _k ∈ Finset.range m, B :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ by
              rw [Finset.mem_Ico] at hℓ
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                rw [norm_mul]; dsimp only [φ, ψ]; rw [norm_stdExp, one_mul]
                exact norm_sum_Ico_digitSum_stdExp_le hq hb hcop hℓ.1 hℓ.2 hYZ
                  ((k : ℝ) / (m : ℝ))))
        _ = _ := by simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]
    have hcoeff : ((b : ℝ) * (m : ℝ))⁻¹ * (((b - 1 : ℕ) : ℝ) * (m : ℝ)) ≤ 1 := by
      rw [show ((b : ℝ) * (m : ℝ))⁻¹ * (((b - 1 : ℕ) : ℝ) * (m : ℝ)) =
        ((b - 1 : ℕ) : ℝ) / (b : ℝ) by field_simp, div_le_one hbR]
      exact Nat.cast_le.mpr (Nat.sub_le b 1)
    have hB : 0 ≤ B := by positivity
    calc _ ≤ ((b : ℝ) * (m : ℝ))⁻¹ * (((b - 1 : ℕ) : ℝ) * (m : ℝ) * B) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((b : ℝ) * (m : ℝ))⁻¹ * (((b - 1 : ℕ) : ℝ) * (m : ℝ))) * B := by ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hcoeff hB
      _ = B := one_mul _
  have hS_sub_A : |(S.card : ℝ) - (A.card : ℝ) / (b : ℝ)| ≤ ‖E‖ := by
    have hdiffC : (((S.card : ℝ) - (A.card : ℝ) / (b : ℝ) : ℝ) : ℂ) = E := by
      push_cast; rw [hdecomp]; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiffC]
  have hA_sub : |(A.card : ℝ) / (b : ℝ) - ((Z - Y : ℕ) : ℝ) / ((b : ℝ) * m)| ≤ 1 := by
    rw [show (A.card : ℝ) / (b : ℝ) - ((Z - Y : ℕ) : ℝ) / ((b : ℝ) * m) =
      ((A.card : ℝ) - ((Z - Y : ℕ) : ℝ) / (m : ℝ)) / (b : ℝ) by field_simp,
      abs_div, abs_of_pos hbR, div_le_one hbR]
    exact (abs_card_Ico_filter_modEq_sub_le hm hYZ.le r).trans
      (by exact_mod_cast (by omega : 1 ≤ b))
  have hpow_ge : (1 : ℝ) ≤ ((Z - Y : ℕ) : ℝ) ^ gelfondLambda q b :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Z - Y)) (gelfondLambda_pos hq hb).le
  have htri := abs_add_le ((S.card : ℝ) - (A.card : ℝ) / (b : ℝ))
    ((A.card : ℝ) / (b : ℝ) - ((Z - Y : ℕ) : ℝ) / ((b : ℝ) * m))
  simp only [sub_add_sub_cancel] at htri; linarith

private lemma rpow_add_le_add_rpow {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (u + v) ^ p ≤ u ^ p + v ^ p := by
  by_cases huv : u + v = 0
  · simp [show u = 0 by linarith, show v = 0 by linarith, Real.zero_rpow hp0.ne']
  · have hpos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
    have hpow_pos : 0 < (u + v) ^ p := Real.rpow_pos_of_pos hpos p
    have hu_le : u / (u + v) ≤ (u / (u + v)) ^ p := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hu hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hp0.le hp1
    have hv_le : v / (u + v) ≤ (v / (u + v)) ^ p := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hv hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hp0.le hp1
    have h1 : (1 : ℝ) ≤ (u / (u + v)) ^ p + (v / (u + v)) ^ p := by
      linarith [show u / (u + v) + v / (u + v) = 1 by field_simp]
    rw [Real.div_rpow hu hpos.le, Real.div_rpow hv hpos.le] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hpow_pos.le
    rwa [one_mul, add_mul, div_mul_cancel₀ _ hpow_pos.ne', div_mul_cancel₀ _ hpow_pos.ne'] at h2

/-- Gelfond's 1968 uniform equidistribution theorem on an arbitrary real interval `[y, z)` with
`0 ≤ y < z`, uniformly in `a, r : ℤ`, `m ≥ 1`, and `y, z`. The additive `+ 1` inside
`((z - y) ^ λ + 1)` handles the short-interval regime `0 < z - y < 1`. -/
theorem abs_card_digitSum_progression_sub_le {q b m : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime b (q - 1)) (hm : 1 ≤ m)
    {y z : ℝ} (hy : 0 ≤ y) (hyz : y < z) (a r : ℤ) :
    |(((Finset.Ico (Int.toNat ⌈y⌉) (Int.toNat ⌈z⌉)).filter fun n : ℕ ↦
        Nat.digitSum q n % b = Int.natMod a b ∧ (n : ℤ) ≡ r [ZMOD (m : ℤ)]).card : ℝ) -
        (z - y) / ((b : ℝ) * m)| ≤
      (4 * (q : ℝ) ^ 2 + 2) * ((z - y) ^ gelfondLambda q b + 1) := by
  have hbm : (1 : ℝ) ≤ (b : ℝ) * m := by
    have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hlam0 : 0 < gelfondLambda q b := gelfondLambda_pos hq hb
  have hlam1 : gelfondLambda q b < 1 := gelfondLambda_lt_one hq hb
  set Y : ℕ := Int.toNat ⌈y⌉
  set Z : ℕ := Int.toNat ⌈z⌉
  have hY_cast : (Y : ℝ) = (⌈y⌉ : ℝ) := by
    dsimp [Y]; exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hy)
  have hZ_cast : (Z : ℝ) = (⌈z⌉ : ℝ) := by
    dsimp [Z]; exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (by linarith))
  have hY_lo : y ≤ (Y : ℝ) := hY_cast ▸ Int.le_ceil y
  have hY_hi : (Y : ℝ) < y + 1 := hY_cast ▸ Int.ceil_lt_add_one y
  have hZ_lo : z ≤ (Z : ℝ) := hZ_cast ▸ Int.le_ceil z
  have hZ_hi : (Z : ℝ) < z + 1 := hZ_cast ▸ Int.ceil_lt_add_one z
  have hY_le_Z : Y ≤ Z := by
    have : (Y : ℝ) ≤ (Z : ℝ) := by rw [hY_cast, hZ_cast]; exact_mod_cast Int.ceil_mono hyz.le
    exact_mod_cast this
  rcases eq_or_lt_of_le hY_le_Z with hYZ_eq | hYZ_lt
  · rw [hYZ_eq, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_sub,
      abs_neg, abs_of_nonneg (by positivity)]
    have hdiv_le : (z - y) / ((b : ℝ) * m) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hYZR : (Y : ℝ) = (Z : ℝ) := by exact_mod_cast hYZ_eq
      linarith
    have hpow_nonneg : 0 ≤ (z - y) ^ gelfondLambda q b := by positivity
    nlinarith
  · have hmain := abs_card_Ico_digitSum_progression_sub_le hq hb hcop hm hYZ_lt a r
    have hZY_cast : ((Z - Y : ℕ) : ℝ) = (Z : ℝ) - (Y : ℝ) := Nat.cast_sub hYZ_lt.le
    have hrpow_le : ((Z - Y : ℕ) : ℝ) ^ gelfondLambda q b ≤ (z - y) ^ gelfondLambda q b + 1 := by
      calc ((Z - Y : ℕ) : ℝ) ^ gelfondLambda q b
          ≤ ((z - y) + 1) ^ gelfondLambda q b :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [hZY_cast]; linarith) hlam0.le
        _ ≤ (z - y) ^ gelfondLambda q b + (1 : ℝ) ^ gelfondLambda q b :=
            rpow_add_le_add_rpow (by linarith) zero_le_one hlam0 hlam1.le
        _ = (z - y) ^ gelfondLambda q b + 1 := by rw [Real.one_rpow]
    have hshift_err : |((Z - Y : ℕ) : ℝ) / ((b : ℝ) * m) - (z - y) / ((b : ℝ) * m)| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (b : ℝ) * m),
        div_le_one (by linarith)]
      exact (abs_le.mpr ⟨by rw [hZY_cast]; linarith, by rw [hZY_cast]; linarith⟩).trans hbm
    let c := (((Finset.Ico Y Z).filter fun n : ℕ ↦
      Nat.digitSum q n % b = Int.natMod a b ∧ (n : ℤ) ≡ r [ZMOD (m : ℤ)]).card : ℝ)
    have htri := abs_add_le (c - ((Z - Y : ℕ) : ℝ) / ((b : ℝ) * m))
      (((Z - Y : ℕ) : ℝ) / ((b : ℝ) * m) - (z - y) / ((b : ℝ) * m))
    simp only [sub_add_sub_cancel] at htri
    have hpow_nonneg : 0 ≤ (z - y) ^ gelfondLambda q b := by positivity
    nlinarith

/-- Gelfond's 1968 uniform equidistribution theorem on a real interval `[y, z)` of length at least
`1` (`0 ≤ y` and `1 ≤ z - y`), with pure power error `(8 * q ^ 2 + 4) * (z - y) ^ λ`. -/
theorem abs_card_digitSum_progression_sub_le_of_one_le {q b m : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime b (q - 1)) (hm : 1 ≤ m)
    {y z : ℝ} (hy : 0 ≤ y) (h1 : 1 ≤ z - y) (a r : ℤ) :
    |(((Finset.Ico (Int.toNat ⌈y⌉) (Int.toNat ⌈z⌉)).filter fun n : ℕ ↦
        Nat.digitSum q n % b = Int.natMod a b ∧ (n : ℤ) ≡ r [ZMOD (m : ℤ)]).card : ℝ) -
        (z - y) / ((b : ℝ) * m)| ≤ (8 * (q : ℝ) ^ 2 + 4) * (z - y) ^ gelfondLambda q b := by
  have h := abs_card_digitSum_progression_sub_le hq hb hcop hm hy (by linarith) a r
  have hpow := Real.one_le_rpow h1 (gelfondLambda_pos hq hb).le
  nlinarith

/-- Gelfond's 1968 theorem on the equidistribution of the base-`q` sum of digits modulo `b` in an
arithmetic progression modulo `m` over `0 ≤ n < N`. -/
theorem gelfond_theorem {q b m a r N : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (hm : 1 ≤ m) (hcop : Nat.Coprime b (q - 1))
    (ha : a < b) (hr : r < m) (hN : 1 ≤ N) :
    |(((Finset.range N).filter fun n ↦ Nat.digitSum q n % b = a ∧ n % m = r).card : ℝ) -
        (N : ℝ) / ((b : ℝ) * m)| ≤ (4 * (q : ℝ) ^ 2 + 1) * (N : ℝ) ^ gelfondLambda q b := by
  have h := abs_card_Ico_digitSum_progression_sub_le hq hb hcop hm (by omega : 0 < N) (a : ℤ) r
  have hnm : Int.natMod (a : ℤ) b = a := by
    rw [Int.natMod, ← Int.natCast_emod, Nat.mod_eq_of_lt ha]; exact Int.toNat_natCast a
  have hfilter : (Finset.Ico 0 N).filter (fun n : ℕ ↦
        Nat.digitSum q n % b = Int.natMod (a : ℤ) b ∧ (n : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)]) =
      (Finset.range N).filter (fun n : ℕ ↦ Nat.digitSum q n % b = a ∧ n % m = r) := by
    rw [Nat.Ico_zero_eq_range]
    exact Finset.filter_congr fun n _ ↦ by
      rw [hnm, Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hr]
  simpa only [hfilter, Nat.sub_zero] using h

end Gelfond

end PaperLib.NumberTheory.Analytic
