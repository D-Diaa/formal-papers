/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Collatz.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import PaperLib.NumberTheory.ArithmeticFunction.Collatz.KrasikovPowerBounds

/-!
# Backward Preimage Counting and the Applegate–Krasikov–Lagarias Bound for the Collatz Map

This module formalizes the integer shortened Collatz map
`PaperLib.NumberTheory.Collatz.shortenedCollatzStep`, its backward preimage basin
`PaperLib.NumberTheory.Collatz.collatzPreimageSet` and bounded counting function
`PaperLib.NumberTheory.Collatz.collatzPreimageCount` ($\pi_a(x)$), and proves the Krasikov
difference-inequality lower bound of Applegate and Lagarias (*Math. Comp.* **64** (1995), 949–968,
Theorem 1.1) under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Collatz.shortenedCollatzStep`: the shortened Collatz ($3n + 1$) map on
  `ℤ`, sending even `n` to `n / 2` and odd `n` to `(3 * n + 1) / 2`.
* `PaperLib.NumberTheory.Collatz.collatzPreimageSet`: backward trajectory basin of `a : ℤ` under
  `shortenedCollatzStep`.
* `PaperLib.NumberTheory.Collatz.collatzPreimageCount`: bounded preimage counting function
  $\pi_a(x)$.

## Main results

* `PaperLib.NumberTheory.Collatz.shortenedCollatzStep_natCast`,
  `PaperLib.NumberTheory.Collatz.iterate_shortenedCollatzStep_natCast`: agreement of
  `shortenedCollatzStep` on nonnegative integers with `PaperLib.Nat.collatzStep`.
* `PaperLib.NumberTheory.Collatz.finite_abs_cast_le`,
  `PaperLib.NumberTheory.Collatz.collatzPreimageCount_mono`,
  `PaperLib.NumberTheory.Collatz.one_le_collatzPreimageCount_of_abs_le`,
  `PaperLib.NumberTheory.Collatz.collatzPreimageCount_eq_zero_of_neg`,
  `PaperLib.NumberTheory.Collatz.collatzPreimageSet_zero_eq_singleton`,
  `PaperLib.NumberTheory.Collatz.collatzPreimageCount_zero_eq_one`,
  `PaperLib.NumberTheory.Collatz.collatzPreimageCount_neg_two_one`: finiteness of height balls,
  monotonicity, positivity for `|(a : ℝ)| ≤ x`, and sharpness at `a = 0` and `a = -2, x = 1`.
* `PaperLib.NumberTheory.Collatz.applegate_krasikov_lagarias`: for every integer `a` with
  `a % 3 ≠ 0`, there exists `c > 0` such that `c * x ^ (81 / 100 : ℝ) ≤ collatzPreimageCount a x`
  for all `x ≥ |(a : ℝ)|`.
* `PaperLib.NumberTheory.Collatz.infinite_collatzPreimageSet_of_mod_three_ne_zero`: infinitude of
  backward Collatz preimage basins for integers not divisible by `3`.

## References

* D. Applegate and J. C. Lagarias, *Density bounds for the $3x + 1$ problem. II. Krasikov
  inequalities*, Mathematics of Computation **64** (1995), no. 210, 949–968, doi:10.2307/2153346.
* I. Krasikov and J. C. Lagarias, *Bounds for the $3x + 1$ problem using difference inequalities*,
  Acta Arithmetica **109** (2003), no. 3, 237–258, doi:10.4064/aa109-3-4.
* J. C. Lagarias, *The $3x + 1$ problem and its generalizations*, The American Mathematical Monthly
  **92** (1985), no. 1, 3–23, doi:10.2307/2322189.

## Tags

Collatz problem, backward preimage counting, Krasikov inequalities, Applegate–Lagarias bound
-/

public section

open Set

namespace PaperLib.NumberTheory.Collatz

/-- The shortened Collatz ($3n + 1$) map on `ℤ`: sends even `n` to `n / 2` and odd `n` to
`(3 * n + 1) / 2`. -/
def shortenedCollatzStep (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `0` is a fixed point of `shortenedCollatzStep`. -/
@[simp]
theorem shortenedCollatzStep_zero : shortenedCollatzStep 0 = 0 := by
  norm_num [shortenedCollatzStep]

/-- `-1` is a fixed point of `shortenedCollatzStep`. -/
@[simp]
theorem shortenedCollatzStep_neg_one : shortenedCollatzStep (-1) = -1 := by
  norm_num [shortenedCollatzStep]

/-- `shortenedCollatzStep` sends `1` to `2`. -/
@[simp]
theorem shortenedCollatzStep_one : shortenedCollatzStep 1 = 2 := by
  norm_num [shortenedCollatzStep]

/-- `shortenedCollatzStep` sends `2` to `1`. -/
@[simp]
theorem shortenedCollatzStep_two : shortenedCollatzStep 2 = 1 := by
  norm_num [shortenedCollatzStep]

/-- On nonnegative integers `(m : ℤ)`, `shortenedCollatzStep` agrees with
`PaperLib.Nat.collatzStep`. -/
theorem shortenedCollatzStep_natCast (m : ℕ) :
    shortenedCollatzStep (m : ℤ) = (PaperLib.Nat.collatzStep m : ℤ) := by
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨k, rfl⟩ := hm
    have hev : ((k + k : ℕ) : ℤ) % 2 = 0 := by omega
    simp only [shortenedCollatzStep, hev, ↓reduceIte, PaperLib.Nat.collatzStep_of_even ⟨k, rfl⟩]
    omega
  · obtain ⟨k, rfl⟩ := hm
    have hodd : ¬ (((2 * k + 1 : ℕ) : ℤ) % 2 = 0) := by omega
    simp only [shortenedCollatzStep, hodd, ↓reduceIte, PaperLib.Nat.collatzStep_of_odd ⟨k, rfl⟩]
    omega

/-- Iterating `shortenedCollatzStep` on `(m : ℤ)` agrees with iterating
`PaperLib.Nat.collatzStep`. -/
theorem iterate_shortenedCollatzStep_natCast (k m : ℕ) :
    (shortenedCollatzStep^[k]) (m : ℤ) = ((PaperLib.Nat.collatzStep^[k]) m : ℤ) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shortenedCollatzStep_natCast, ih]

/-- Backward trajectory basin of `a : ℤ` under `shortenedCollatzStep`: the set of integers iterated
to `a` in finitely many steps. -/
def collatzPreimageSet (a : ℤ) : Set ℤ :=
  {n : ℤ | ∃ k : ℕ, (shortenedCollatzStep^[k]) n = a}

/-- Membership in `collatzPreimageSet a` holds iff some finite iterate reaches `a`. -/
theorem mem_collatzPreimageSet_iff {a n : ℤ} :
    n ∈ collatzPreimageSet a ↔ ∃ k : ℕ, (shortenedCollatzStep^[k]) n = a :=
  Iff.rfl

/-- Every integer belongs to its own backward Collatz preimage basin (`k = 0`). -/
theorem self_mem_collatzPreimageSet (a : ℤ) : a ∈ collatzPreimageSet a :=
  ⟨0, rfl⟩

/-- Every real height ball `{n : ℤ | |(n : ℝ)| ≤ x}` is finite. -/
theorem finite_abs_cast_le (x : ℝ) : {n : ℤ | |(n : ℝ)| ≤ x}.Finite := by
  by_cases hx : x < 0
  · have hemp : {n : ℤ | |(n : ℝ)| ≤ x} = ∅ := by
      ext n
      simp only [mem_ofPred, mem_empty_iff_false, iff_false]
      have h0 : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
      linarith
    rw [hemp]
    exact finite_empty
  · push Not at hx
    let M : ℤ := ⌊x⌋ + 1
    refine (Set.finite_Icc (-M) M).subset fun n hn ↦ ?_
    have hlt : |(n : ℝ)| < (M : ℝ) := by
      have hfl : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      simpa [M] using lt_of_le_of_lt hn hfl
    rw [abs_lt] at hlt
    exact ⟨le_of_lt (by exact_mod_cast hlt.1), le_of_lt (by exact_mod_cast hlt.2)⟩

/-- Bounded preimage counting function $\pi_a(x) = |\{n \in \mathbb{Z} : |n| \le x \text{ and }
T^k(n) = a \text{ for some } k \ge 0\}|$. -/
noncomputable def collatzPreimageCount (a : ℤ) (x : ℝ) : ℕ :=
  ({n : ℤ | |(n : ℝ)| ≤ x ∧ n ∈ collatzPreimageSet a}).ncard

/-- `collatzPreimageCount a` is monotone on `ℝ`. -/
theorem collatzPreimageCount_mono (a : ℤ) {x y : ℝ} (hxy : x ≤ y) :
    collatzPreimageCount a x ≤ collatzPreimageCount a y := by
  apply Set.ncard_le_ncard
  · exact fun n hn ↦ ⟨hn.1.trans hxy, hn.2⟩
  · exact (finite_abs_cast_le y).subset fun n hn ↦ hn.1

/-- Whenever `|(a : ℝ)| ≤ x`, `a` itself contributes to `collatzPreimageCount a x ≥ 1`. -/
theorem one_le_collatzPreimageCount_of_abs_le (a : ℤ) {x : ℝ} (hx : |(a : ℝ)| ≤ x) :
    1 ≤ collatzPreimageCount a x := by
  have hsub : ({a} : Set ℤ) ⊆ {n : ℤ | |(n : ℝ)| ≤ x ∧ n ∈ collatzPreimageSet a} := by
    intro n hn
    rw [mem_singleton_iff] at hn
    subst hn
    exact ⟨hx, self_mem_collatzPreimageSet _⟩
  rw [collatzPreimageCount, ← Set.ncard_singleton a]
  exact Set.ncard_le_ncard hsub ((finite_abs_cast_le x).subset fun _ hn ↦ hn.1)

/-- For `x < 0`, `collatzPreimageCount a x = 0`. -/
theorem collatzPreimageCount_eq_zero_of_neg (a : ℤ) {x : ℝ} (hx : x < 0) :
    collatzPreimageCount a x = 0 := by
  have hemp : {n : ℤ | |(n : ℝ)| ≤ x ∧ n ∈ collatzPreimageSet a} = ∅ := by
    ext n
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and]
    intro hle
    have h0 : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
    linarith
  rw [collatzPreimageCount, hemp, Set.ncard_empty]

private theorem shortenedCollatzStep_eq_zero_iff (n : ℤ) :
    shortenedCollatzStep n = 0 ↔ n = 0 := by
  dsimp [shortenedCollatzStep]
  split_ifs with h
  · omega
  · omega

/-- Sharpness of `a % 3 ≠ 0` at `a = 0`: the only integer iterated to `0` by
`shortenedCollatzStep` is `0` itself. -/
theorem collatzPreimageSet_zero_eq_singleton :
    collatzPreimageSet 0 = {0} := by
  ext n
  simp only [mem_collatzPreimageSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing n with
    | zero => simpa using hk
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      exact (shortenedCollatzStep_eq_zero_iff n).mp (ih (n := shortenedCollatzStep n) hk)
  · rintro rfl
    exact ⟨0, rfl⟩

/-- At `a = 0` (`3 ∣ a`), `collatzPreimageCount 0 x = 1` for every `x ≥ 0`, so no power-law growth
`c * x ^ 0.81` (`c > 0`) can hold for all `x ≥ 0`. -/
theorem collatzPreimageCount_zero_eq_one {x : ℝ} (hx : 0 ≤ x) :
    collatzPreimageCount 0 x = 1 := by
  have heq : {n : ℤ | |(n : ℝ)| ≤ x ∧ n ∈ collatzPreimageSet 0} = {0} := by
    ext n
    rw [collatzPreimageSet_zero_eq_singleton]
    simp only [mem_ofPred, mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl
    simpa using hx
  rw [collatzPreimageCount, heq, Set.ncard_singleton]

/-- Sharpness of `|(a : ℝ)| ≤ x` versus `(a : ℝ) ≤ x` for negative non-multiples of `3`: at
`a = -2` (`(-2) % 3 ≠ 0`) and `x = 1` (`(-2 : ℝ) ≤ 1 < |-2|`), `collatzPreimageCount (-2) 1 = 0`. -/
theorem collatzPreimageCount_neg_two_one :
    collatzPreimageCount (-2) 1 = 0 := by
  have hemp : {n : ℤ | |(n : ℝ)| ≤ 1 ∧ n ∈ collatzPreimageSet (-2)} = ∅ := by
    ext n
    simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and]
    intro hn ⟨k, hk⟩
    have hbounds : -1 ≤ n ∧ n ≤ 1 := by
      rw [← Int.cast_abs] at hn
      have habs : |n| ≤ 1 := by exact_mod_cast hn
      exact abs_le.mp habs
    have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hfix : (shortenedCollatzStep^[k]) (-1) = -1 :=
        Function.iterate_fixed shortenedCollatzStep_neg_one k
      omega
    · have hfix : (shortenedCollatzStep^[k]) 0 = 0 :=
        Function.iterate_fixed shortenedCollatzStep_zero k
      omega
    · have hpos : (shortenedCollatzStep^[k]) (1 : ℤ) = ((PaperLib.Nat.collatzStep^[k]) 1 : ℤ) :=
        iterate_shortenedCollatzStep_natCast k 1
      rw [hpos] at hk
      omega
  rw [collatzPreimageCount, hemp, Set.ncard_empty]

private theorem shortenedCollatzStep_two_mul (m : ℤ) :
    shortenedCollatzStep (2 * m) = m := by
  have hev : (2 * m) % 2 = 0 := by omega
  rw [shortenedCollatzStep, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
  omega

private theorem iterate_shortenedCollatzStep_two_pow_mul (k : ℕ) (m : ℤ) :
    (shortenedCollatzStep^[k]) ((2 : ℤ) ^ k * m) = m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hpow : (2 : ℤ) ^ (k + 1) * m = 2 * ((2 : ℤ) ^ k * m) := by ring
    rw [hpow, Function.iterate_succ_apply, shortenedCollatzStep_two_mul, ih]

private theorem two_pow_mul_mem_collatzPreimageSet (k : ℕ) (m : ℤ) :
    (2 : ℤ) ^ k * m ∈ collatzPreimageSet m :=
  ⟨k, iterate_shortenedCollatzStep_two_pow_mul k m⟩

private theorem two_pow_mul_mod_three_ne_zero (k : ℕ) {m : ℤ} (hm : m % 3 ≠ 0) :
    ((2 : ℤ) ^ k * m) % 3 ≠ 0 := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    have hpow : (2 : ℤ) ^ (k + 1) * m = 2 * ((2 : ℤ) ^ k * m) := by ring
    rw [hpow]
    omega

private theorem collatzPreimageSet_trans {a b c : ℤ} (hab : a ∈ collatzPreimageSet b)
    (hbc : b ∈ collatzPreimageSet c) : a ∈ collatzPreimageSet c := by
  obtain ⟨k₁, hk₁⟩ := hab
  obtain ⟨k₂, hk₂⟩ := hbc
  refine ⟨k₂ + k₁, ?_⟩
  rw [Function.iterate_add_apply, hk₁, hk₂]

private theorem exists_aperiodic_seed {a : ℤ} (ha : a % 3 ≠ 0) :
    ∃ a₁ : ℤ, a₁ ∈ collatzPreimageSet a ∧ a₁ % 3 ≠ 0 ∧
      ∀ m ∈ collatzPreimageSet a₁, ∀ p : ℕ, 1 ≤ p → (shortenedCollatzStep^[p]) m ≠ m := by
  by_cases hper : ∃ m ∈ collatzPreimageSet a, ∃ p : ℕ, 1 ≤ p ∧ (shortenedCollatzStep^[p]) m = m
  · obtain ⟨m₀, ⟨s, hs⟩, p, hp1, hmp⟩ := hper
    have hap : (shortenedCollatzStep^[p]) a = a := by
      rw [← hs, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hmp]
    have hmul_per : ∀ t : ℕ, (shortenedCollatzStep^[p * t]) a = a := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hpt : p * (t + 1) = p + p * t := by ring
        rw [hpt, Function.iterate_add_apply, ih, hap]
    have hmod_per : ∀ q : ℕ, (shortenedCollatzStep^[q]) a = (shortenedCollatzStep^[q % p]) a := by
      intro q
      conv_lhs => rw [← Nat.div_add_mod q p, Nat.add_comm]
      rw [Function.iterate_add_apply, hmul_per]
    let k : ℕ := ((Finset.range p).sup fun j ↦ ((shortenedCollatzStep^[j]) a).natAbs) + 1
    have horbit_lt : ∀ q : ℕ, |(shortenedCollatzStep^[q]) a| < (k : ℤ) := by
      intro q
      rw [hmod_per q, ← Int.natCast_natAbs]
      have hmem : q % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt q hp1)
      have hle : ((shortenedCollatzStep^[q % p]) a).natAbs ≤
          (Finset.range p).sup fun j ↦ ((shortenedCollatzStep^[j]) a).natAbs :=
        Finset.le_sup (f := fun j ↦ ((shortenedCollatzStep^[j]) a).natAbs) hmem
      omega
    let a₁ : ℤ := (2 : ℤ) ^ k * a
    refine ⟨a₁, two_pow_mul_mem_collatzPreimageSet k a, two_pow_mul_mod_three_ne_zero k ha, ?_⟩
    intro m ⟨t, ht⟩ r hr1 hmr
    have ha₁_per : (shortenedCollatzStep^[r]) a₁ = a₁ := by
      rw [← ht, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hmr]
    have ha_pos : 1 ≤ |a| := by
      have hne : a ≠ 0 := by omega
      exact Int.one_le_abs hne
    by_cases hrk : r < k
    · have hsplit : (2 : ℤ) ^ k * a = (2 : ℤ) ^ r * ((2 : ℤ) ^ (k - r) * a) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hrk.le]
      have hiter : (shortenedCollatzStep^[r]) a₁ = (2 : ℤ) ^ (k - r) * a := by
        dsimp [a₁]
        rw [hsplit, iterate_shortenedCollatzStep_two_pow_mul]
      rw [hiter] at ha₁_per
      have hpow_lt : (2 : ℤ) ^ (k - r) < (2 : ℤ) ^ k :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have habs_eq : |(2 : ℤ) ^ (k - r) * a| = |a₁| := congrArg abs ha₁_per
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (k - r)),
        show |a₁| = (2 : ℤ) ^ k * |a| by
          dsimp [a₁]
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k)]] at habs_eq
      nlinarith
    · have hge : k ≤ r := Nat.le_of_not_lt hrk
      have hiter : (shortenedCollatzStep^[r]) a₁ = (shortenedCollatzStep^[r - k]) a := by
        have hr_eq : r = (r - k) + k := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [hr_eq]
        rw [Function.iterate_add_apply]
        exact congrArg (shortenedCollatzStep^[r - k])
          (iterate_shortenedCollatzStep_two_pow_mul k a)
      rw [hiter] at ha₁_per
      have hlt_k : |a₁| < (k : ℤ) := by
        rw [← ha₁_per]
        exact horbit_lt (r - k)
      have hk_lt_pow : (k : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast k.lt_two_pow_self
      have ha₁_ge : (2 : ℤ) ^ k ≤ |a₁| := by
        dsimp [a₁]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k)]
        nlinarith
      linarith
  · push Not at hper
    exact ⟨a, self_mem_collatzPreimageSet a, ha, hper⟩

private theorem exists_large_aperiodic_seed {a : ℤ} (ha : a % 3 ≠ 0) :
    ∃ a₂ : ℤ, a₂ ∈ collatzPreimageSet a ∧ a₂ % 3 ≠ 0 ∧
      ∀ m ∈ collatzPreimageSet a₂,
        500 ≤ |m| ∧ ∀ p : ℕ, 1 ≤ p → (shortenedCollatzStep^[p]) m ≠ m := by
  classical
  obtain ⟨a₁, ha₁_mem, ha₁_mod, ha₁_aper⟩ := exists_aperiodic_seed ha
  have hF_fin : {z : ℤ | |(z : ℝ)| ≤ 500 ∧ z ∈ collatzPreimageSet a₁}.Finite :=
    (finite_abs_cast_le 500).subset fun _ hz ↦ hz.1
  let stopIdx : ℤ → ℕ := fun z ↦
    if hz : ∃ k : ℕ, (shortenedCollatzStep^[k]) z = a₁ then Classical.choose hz else 0
  have hstop_uniq : ∀ {z : ℤ}, z ∈ collatzPreimageSet a₁ → ∀ {j : ℕ},
      (shortenedCollatzStep^[j]) z = a₁ → j = stopIdx z := by
    intro z hz j hj
    have hz_ex : ∃ k : ℕ, (shortenedCollatzStep^[k]) z = a₁ := hz
    have hs : (shortenedCollatzStep^[stopIdx z]) z = a₁ := by
      simp only [stopIdx, hz_ex, ↓reduceDIte]
      exact Classical.choose_spec hz_ex
    rcases lt_trichotomy j (stopIdx z) with hlt | heq | hgt
    · exfalso
      have hper : (shortenedCollatzStep^[stopIdx z - j]) a₁ = a₁ := by
        have hsplit : stopIdx z = (stopIdx z - j) + j := (Nat.sub_add_cancel hlt.le).symm
        calc
          (shortenedCollatzStep^[stopIdx z - j]) a₁
            = (shortenedCollatzStep^[stopIdx z - j]) ((shortenedCollatzStep^[j]) z) := by rw [hj]
          _ = (shortenedCollatzStep^[stopIdx z]) z := by
            rw [← Function.iterate_add_apply, ← hsplit]
          _ = a₁ := hs
      exact ha₁_aper a₁ (self_mem_collatzPreimageSet a₁) (stopIdx z - j) (by omega) hper
    · exact heq
    · exfalso
      have hper : (shortenedCollatzStep^[j - stopIdx z]) a₁ = a₁ := by
        have hsplit : j = (j - stopIdx z) + stopIdx z := (Nat.sub_add_cancel hgt.le).symm
        calc
          (shortenedCollatzStep^[j - stopIdx z]) a₁
            = (shortenedCollatzStep^[j - stopIdx z]) ((shortenedCollatzStep^[stopIdx z]) z) := by
              rw [hs]
          _ = (shortenedCollatzStep^[j]) z := by
            rw [← Function.iterate_add_apply, ← hsplit]
          _ = a₁ := hj
      exact ha₁_aper a₁ (self_mem_collatzPreimageSet a₁) (j - stopIdx z) (by omega) hper
  let K : ℕ := (hF_fin.toFinset.sup stopIdx) + 1
  let a₂ : ℤ := (2 : ℤ) ^ K * a₁
  refine ⟨a₂, collatzPreimageSet_trans (two_pow_mul_mem_collatzPreimageSet K a₁) ha₁_mem,
    two_pow_mul_mod_three_ne_zero K ha₁_mod, ?_⟩
  intro m hm_a₂
  have hm_a₁ : m ∈ collatzPreimageSet a₁ :=
    collatzPreimageSet_trans hm_a₂ (two_pow_mul_mem_collatzPreimageSet K a₁)
  refine ⟨?_, ha₁_aper m hm_a₁⟩
  by_contra hlt500
  have habs_le : |(m : ℝ)| ≤ 500 := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |m| ≤ 500 by omega)
  have hm_fin : m ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr ⟨habs_le, hm_a₁⟩
  have hsup_le : stopIdx m ≤ hF_fin.toFinset.sup stopIdx := Finset.le_sup hm_fin
  obtain ⟨j, hj⟩ := hm_a₂
  have hKj : (shortenedCollatzStep^[K + j]) m = a₁ := by
    rw [Function.iterate_add_apply, hj]
    exact iterate_shortenedCollatzStep_two_pow_mul K a₁
  have heq := hstop_uniq hm_a₁ hKj
  omega

private theorem child_collatzPreimageCount_lt {a₂ m m' : ℤ} {x : ℝ}
    (haper : ∀ z ∈ collatzPreimageSet a₂, ∀ p : ℕ, 1 ≤ p → (shortenedCollatzStep^[p]) z ≠ z)
    (hm_mem : m ∈ collatzPreimageSet a₂) (hhit : shortenedCollatzStep m' = m)
    (hx : |(m : ℝ)| ≤ x) :
    collatzPreimageCount m' x < collatzPreimageCount m x := by
  have hm'_mem : m' ∈ collatzPreimageSet a₂ :=
    collatzPreimageSet_trans ⟨1, hhit⟩ hm_mem
  have hsub : {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m'} ⊆
      {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m} := by
    rintro z ⟨hzx, k, hk⟩
    exact ⟨hzx, k + 1, by rw [Function.iterate_succ_apply', hk, hhit]⟩
  have hne : {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m'} ≠
      {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m} := by
    intro heq
    have hm_in : m ∈ {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m} :=
      ⟨hx, self_mem_collatzPreimageSet m⟩
    rw [← heq] at hm_in
    obtain ⟨-, k, hk⟩ := hm_in
    have hper : (shortenedCollatzStep^[k + 1]) m' = m' := by
      rw [Function.iterate_succ_apply, hhit, hk]
    exact haper m' hm'_mem (k + 1) (by omega) hper
  exact Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    ((finite_abs_cast_le x).subset fun _ hz ↦ hz.1)

private theorem disjoint_even_odd_basins {a₂ m b : ℤ}
    (haper : ∀ z ∈ collatzPreimageSet a₂, ∀ p : ℕ, 1 ≤ p → (shortenedCollatzStep^[p]) z ≠ z)
    (hm_mem : m ∈ collatzPreimageSet a₂) (hb_odd : b % 2 ≠ 0)
    (hb_hit : shortenedCollatzStep b = m) :
    Disjoint (collatzPreimageSet (2 * m)) (collatzPreimageSet b) := by
  rw [Set.disjoint_left]
  rintro z ⟨i, hi⟩ ⟨j, hj⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hper : (shortenedCollatzStep^[j - i]) m = m := by
      have hj_eq : j = (j - i - 1) + (i + 1) := by omega
      have hb_iter : (shortenedCollatzStep^[j - i - 1]) m = b := by
        calc
          (shortenedCollatzStep^[j - i - 1]) m
            = (shortenedCollatzStep^[j - i - 1]) (shortenedCollatzStep (2 * m)) := by
              rw [shortenedCollatzStep_two_mul]
          _ = (shortenedCollatzStep^[j - i - 1]) ((shortenedCollatzStep^[i + 1]) z) := by
            rw [Function.iterate_succ_apply', hi]
          _ = (shortenedCollatzStep^[j]) z := by rw [← Function.iterate_add_apply, ← hj_eq]
          _ = b := hj
      have hji : j - i = 1 + (j - i - 1) := by omega
      conv_lhs => rw [hji]
      rw [Function.iterate_add_apply, Function.iterate_one, hb_iter, hb_hit]
    exact haper m hm_mem (j - i) (by omega) hper
  · rw [hi] at hj
    omega
  · have hper : (shortenedCollatzStep^[i - j]) m = m := by
      have hi_eq : i = (i - j - 1) + (j + 1) := by omega
      have h2m_iter : (shortenedCollatzStep^[i - j - 1]) m = 2 * m := by
        calc
          (shortenedCollatzStep^[i - j - 1]) m
            = (shortenedCollatzStep^[i - j - 1]) (shortenedCollatzStep b) := by rw [hb_hit]
          _ = (shortenedCollatzStep^[i - j - 1]) ((shortenedCollatzStep^[j + 1]) z) := by
            rw [Function.iterate_succ_apply', hj]
          _ = (shortenedCollatzStep^[i]) z := by rw [← Function.iterate_add_apply, ← hi_eq]
          _ = 2 * m := hi
      have hij : i - j = 1 + (i - j - 1) := by omega
      conv_lhs => rw [hij]
      rw [Function.iterate_add_apply, Function.iterate_one, h2m_iter,
        shortenedCollatzStep_two_mul]
    exact haper m hm_mem (i - j) (by omega) hper

private theorem le_tree_collatzPreimageCount {a₂ : ℤ}
    (hseed : ∀ z ∈ collatzPreimageSet a₂,
      500 ≤ |z| ∧ ∀ p : ℕ, 1 ≤ p → (shortenedCollatzStep^[p]) z ≠ z) :
    ∀ (N : ℕ) {m : ℤ} {x : ℝ},
      m ∈ collatzPreimageSet a₂ → m % 3 ≠ 0 → |(m : ℝ)| ≤ x →
        collatzPreimageCount m x = N →
        (1 / 120000000000000000 : ℝ) * (krasikovWeight (m % 19683).toNat : ℝ) *
          |(m : ℝ)| ^ (-(81 / 100 : ℝ)) * x ^ (81 / 100 : ℝ) ≤
            (collatzPreimageCount m x : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m x hm_mem hm3 hx hN
    have hm500 : 500 ≤ |m| := (hseed m hm_mem).1
    have haper : ∀ z ∈ collatzPreimageSet a₂, ∀ p : ℕ, 1 ≤ p → (shortenedCollatzStep^[p]) z ≠ z :=
      fun z hz ↦ (hseed z hz).2
    have hm_ne : m ≠ 0 := by omega
    have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm_ne)
    have hx0 : 0 ≤ x := le_trans hm_pos.le hx
    by_cases hx2 : x < |((2 * m : ℤ) : ℝ)|
    · have h1 : (1 : ℝ) ≤ (collatzPreimageCount m x : ℝ) := by
        exact_mod_cast one_le_collatzPreimageCount_of_abs_le m hx
      have h2m_abs : |((2 * m : ℤ) : ℝ)| = 2 * |(m : ℝ)| := by
        push_cast
        rw [abs_mul]
        norm_num
      rw [h2m_abs] at hx2
      have hx_rpow : x ^ (81 / 100 : ℝ) ≤
          (2 : ℝ) ^ (81 / 100 : ℝ) * |(m : ℝ)| ^ (81 / 100 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hm_pos.le]
        exact Real.rpow_le_rpow hx0 hx2.le (by norm_num)
      have hcancel : |(m : ℝ)| ^ (-(81 / 100 : ℝ)) * |(m : ℝ)| ^ (81 / 100 : ℝ) = 1 := by
        rw [← Real.rpow_add hm_pos]
        norm_num
      have hbase := krasikovWeight_base_rpow_le hm3
      have hprod := mul_le_mul_of_nonneg_left hx_rpow (by positivity :
        0 ≤ (1 / 120000000000000000 : ℝ) * (krasikovWeight (m % 19683).toNat : ℝ) *
          |(m : ℝ)| ^ (-(81 / 100 : ℝ)))
      have heq_rhs :
          (1 / 120000000000000000 : ℝ) * (krasikovWeight (m % 19683).toNat : ℝ) *
              |(m : ℝ)| ^ (-(81 / 100 : ℝ)) *
            ((2 : ℝ) ^ (81 / 100 : ℝ) * |(m : ℝ)| ^ (81 / 100 : ℝ)) =
          (1 / 120000000000000000 : ℝ) * (krasikovWeight (m % 19683).toNat : ℝ) *
            (2 : ℝ) ^ (81 / 100 : ℝ) := by
        calc
          _ = (1 / 120000000000000000 : ℝ) * (krasikovWeight (m % 19683).toNat : ℝ) *
              (2 : ℝ) ^ (81 / 100 : ℝ) *
              (|(m : ℝ)| ^ (-(81 / 100 : ℝ)) * |(m : ℝ)| ^ (81 / 100 : ℝ)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      linarith
    · have hx2_ge : |((2 * m : ℤ) : ℝ)| ≤ x := le_of_not_gt hx2
      have h2m_mem : 2 * m ∈ collatzPreimageSet a₂ :=
        collatzPreimageSet_trans ⟨1, shortenedCollatzStep_two_mul m⟩ hm_mem
      have h2m_lt : collatzPreimageCount (2 * m) x < N := by
        rw [← hN]
        exact child_collatzPreimageCount_lt haper hm_mem (shortenedCollatzStep_two_mul m) hx
      have h2m_mod : (2 * m) % 3 ≠ 0 := by omega
      have ih_even := ih _ h2m_lt h2m_mem h2m_mod hx2_ge rfl
      by_cases hbr : (m % 19683).toNat % 9 = 2 ∨ (m % 19683).toNat % 9 = 8
      · set b : ℤ := (2 * m - 1) / 3
        obtain ⟨hb_odd, hb_eq, hb_mod⟩ := odd_collatz_preimage_props hbr
        obtain ⟨-, hb_abs_le⟩ := odd_collatz_preimage_abs_le hm500 hbr
        have hb_hit : shortenedCollatzStep b = m := by
          rw [shortenedCollatzStep, ite_eq_right_iff.mpr (fun h ↦ absurd h hb_odd)]
          omega
        have hb_mem : b ∈ collatzPreimageSet a₂ :=
          collatzPreimageSet_trans ⟨1, hb_hit⟩ hm_mem
        have hbx : |(b : ℝ)| ≤ x := by linarith
        have hb_lt : collatzPreimageCount b x < N := by
          rw [← hN]
          exact child_collatzPreimageCount_lt haper hm_mem hb_hit hx
        have ih_odd := ih _ hb_lt hb_mem hb_mod hbx rfl
        have hdisj_sets : Disjoint
            {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet (2 * m)}
            {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet b} :=
          (disjoint_even_odd_basins haper hm_mem hb_odd hb_hit).mono
            (fun _ hz ↦ hz.2) (fun _ hz ↦ hz.2)
        have hunion_sub :
            {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet (2 * m)} ∪
              {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet b} ⊆
              {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m} := by
          rintro z (⟨hzx, k, hk⟩ | ⟨hzx, k, hk⟩)
          · exact ⟨hzx, k + 1, by
              rw [Function.iterate_succ_apply', hk, shortenedCollatzStep_two_mul]⟩
          · exact ⟨hzx, k + 1, by rw [Function.iterate_succ_apply', hk, hb_hit]⟩
        have hcnt_sum :
            collatzPreimageCount (2 * m) x + collatzPreimageCount b x ≤
              collatzPreimageCount m x := by
          have hfin_m : {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m}.Finite :=
            (finite_abs_cast_le x).subset fun _ hz ↦ hz.1
          have hfin1 : {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet (2 * m)}.Finite :=
            (finite_abs_cast_le x).subset fun _ hz ↦ hz.1
          have hfin2 : {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet b}.Finite :=
            (finite_abs_cast_le x).subset fun _ hz ↦ hz.1
          rw [collatzPreimageCount, collatzPreimageCount,
            ← Set.ncard_union_eq hdisj_sets hfin1 hfin2]
          exact Set.ncard_le_ncard hunion_sub hfin_m
        have hcnt_real :
            (collatzPreimageCount (2 * m) x : ℝ) + (collatzPreimageCount b x : ℝ) ≤
              (collatzPreimageCount m x : ℝ) := by
          exact_mod_cast hcnt_sum
        have hbound_br := krasikovWeight_branch_rpow_le hm500 hbr
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbound_br (by norm_num : (0 : ℝ) ≤ 1 / 120000000000000000))
          (by positivity : 0 ≤ x ^ (81 / 100 : ℝ))
        have hcast2m : ((2 * m : ℤ) : ℝ) = 2 * (m : ℝ) := by
          push_cast
          ring
        rw [← hcast2m] at hmul
        linarith
      · have hsub : {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet (2 * m)} ⊆
            {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet m} := by
          rintro z ⟨hzx, k, hk⟩
          exact ⟨hzx, k + 1, by
            rw [Function.iterate_succ_apply', hk, shortenedCollatzStep_two_mul]⟩
        have hcnt_le : collatzPreimageCount (2 * m) x ≤ collatzPreimageCount m x :=
          Set.ncard_le_ncard hsub ((finite_abs_cast_le x).subset fun _ hz ↦ hz.1)
        have hcnt_real : (collatzPreimageCount (2 * m) x : ℝ) ≤ (collatzPreimageCount m x : ℝ) := by
          exact_mod_cast hcnt_le
        have hbound_ev := krasikovWeight_even_rpow_le hm3 hbr
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbound_ev (by norm_num : (0 : ℝ) ≤ 1 / 120000000000000000))
          (by positivity : 0 ≤ x ^ (81 / 100 : ℝ))
        have hcast2m : ((2 * m : ℤ) : ℝ) = 2 * (m : ℝ) := by
          push_cast
          ring
        rw [← hcast2m] at hmul
        linarith

/-- **Applegate–Krasikov–Lagarias Theorem (1995)**: for every integer `a` not divisible by `3`,
there exists a constant `c > 0` such that `collatzPreimageCount a x ≥ c * x ^ 0.81` for all
`x ≥ |(a : ℝ)|`. -/
theorem applegate_krasikov_lagarias {a : ℤ} (ha : a % 3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, |(a : ℝ)| ≤ x →
      c * x ^ (81 / 100 : ℝ) ≤ (collatzPreimageCount a x : ℝ) := by
  obtain ⟨a₂, ha₂_mem, ha₂_mod, hseed⟩ := exists_large_aperiodic_seed ha
  have ha₂_ne : a₂ ≠ 0 := by omega
  have ha₂_pos : (0 : ℝ) < |(a₂ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha₂_ne)
  have hr3 : (a₂ % 19683).toNat % 3 ≠ 0 := by omega
  have hw_pos : (0 : ℝ) < (krasikovWeight (a₂ % 19683).toNat : ℝ) := by
    have hlo := (krasikovWeight_bounds hr3).1
    have hpos_nat : 0 < krasikovWeight (a₂ % 19683).toNat := by omega
    exact_mod_cast hpos_nat
  let c₂ : ℝ := (1 / 120000000000000000 : ℝ) * (krasikovWeight (a₂ % 19683).toNat : ℝ) *
    |(a₂ : ℝ)| ^ (-(81 / 100 : ℝ))
  have hc₂_pos : 0 < c₂ := by positivity
  let c : ℝ := min c₂ (|(a₂ : ℝ)| ^ (-(81 / 100 : ℝ)))
  refine ⟨c, lt_min hc₂_pos (by positivity), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := le_trans (abs_nonneg _) hx
  by_cases hxa₂ : |(a₂ : ℝ)| ≤ x
  · have htree := le_tree_collatzPreimageCount hseed (collatzPreimageCount a₂ x)
      (self_mem_collatzPreimageSet a₂) ha₂_mod hxa₂ rfl
    change c₂ * x ^ (81 / 100 : ℝ) ≤ (collatzPreimageCount a₂ x : ℝ) at htree
    have hsub : {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet a₂} ⊆
        {z : ℤ | |(z : ℝ)| ≤ x ∧ z ∈ collatzPreimageSet a} :=
      fun _ hz ↦ ⟨hz.1, collatzPreimageSet_trans hz.2 ha₂_mem⟩
    have hle_nat : collatzPreimageCount a₂ x ≤ collatzPreimageCount a x :=
      Set.ncard_le_ncard hsub ((finite_abs_cast_le x).subset fun _ hz ↦ hz.1)
    have hle_cnt : (collatzPreimageCount a₂ x : ℝ) ≤ (collatzPreimageCount a x : ℝ) := by
      exact_mod_cast hle_nat
    have hc_le : c * x ^ (81 / 100 : ℝ) ≤ c₂ * x ^ (81 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
  · have hlt : x ≤ |(a₂ : ℝ)| := le_of_not_ge hxa₂
    have h1 : (1 : ℝ) ≤ (collatzPreimageCount a x : ℝ) := by
      exact_mod_cast one_le_collatzPreimageCount_of_abs_le a hx
    have hrpow_le : x ^ (81 / 100 : ℝ) ≤ |(a₂ : ℝ)| ^ (81 / 100 : ℝ) :=
      Real.rpow_le_rpow hx0 hlt (by norm_num)
    have hcancel : |(a₂ : ℝ)| ^ (-(81 / 100 : ℝ)) * |(a₂ : ℝ)| ^ (81 / 100 : ℝ) = 1 := by
      rw [← Real.rpow_add ha₂_pos]
      norm_num
    have hc_le : c ≤ |(a₂ : ℝ)| ^ (-(81 / 100 : ℝ)) := min_le_right _ _
    calc
      c * x ^ (81 / 100 : ℝ)
        ≤ |(a₂ : ℝ)| ^ (-(81 / 100 : ℝ)) * |(a₂ : ℝ)| ^ (81 / 100 : ℝ) :=
          mul_le_mul hc_le hrpow_le (by positivity) (by positivity)
      _ = 1 := hcancel
      _ ≤ (collatzPreimageCount a x : ℝ) := h1

/-- Every integer `a` not divisible by `3` has an infinite backward Collatz preimage tree in `ℤ`. -/
theorem infinite_collatzPreimageSet_of_mod_three_ne_zero {a : ℤ} (ha : a % 3 ≠ 0) :
    (collatzPreimageSet a).Infinite := by
  intro hfin
  obtain ⟨c, hc_pos, hbound⟩ := applegate_krasikov_lagarias ha
  let N : ℕ := (collatzPreimageSet a).ncard
  let y : ℝ := max 1 (((N : ℝ) + 1) / c)
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy0 : 0 ≤ y := by linarith
  have hcy : (N : ℝ) + 1 ≤ c * y := by
    have hdiv : ((N : ℝ) + 1) / c ≤ y := le_max_right _ _
    have := mul_le_mul_of_nonneg_left hdiv hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
  let x₀ : ℝ := max |(a : ℝ)| (y ^ 2)
  have hy_le_rpow : y ≤ x₀ ^ (81 / 100 : ℝ) := by
    calc
      y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ ((2 : ℝ) * (81 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
      _ = (y ^ (2 : ℝ)) ^ (81 / 100 : ℝ) := Real.rpow_mul hy0 2 (81 / 100 : ℝ)
      _ = (y ^ 2) ^ (81 / 100 : ℝ) := by norm_num
      _ ≤ x₀ ^ (81 / 100 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by norm_num)
  have h1 : (N : ℝ) + 1 ≤ c * x₀ ^ (81 / 100 : ℝ) :=
    hcy.trans (mul_le_mul_of_nonneg_left hy_le_rpow hc_pos.le)
  have h2 : c * x₀ ^ (81 / 100 : ℝ) ≤ (collatzPreimageCount a x₀ : ℝ) :=
    hbound x₀ (le_max_left _ _)
  have h3 : collatzPreimageCount a x₀ ≤ N :=
    Set.ncard_le_ncard (fun _ hn ↦ hn.2) hfin
  have h3r : (collatzPreimageCount a x₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
  linarith

/-- Explicit formula for `shortenedCollatzStep` on `ℤ`. -/
theorem shortenedCollatzStep_apply (n : ℤ) :
    shortenedCollatzStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  rfl

/-- Explicit cardinality formula for `collatzPreimageCount`. -/
theorem collatzPreimageCount_apply (a : ℤ) (x : ℝ) :
    collatzPreimageCount a x = ({n : ℤ | |(n : ℝ)| ≤ x ∧ n ∈ collatzPreimageSet a}).ncard := by
  rfl

end PaperLib.NumberTheory.Collatz

end
