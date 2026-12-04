module

public import PaperLib.NumberTheory.LSeries.SubringZeta.Counting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bhargava's Subring Growth Conjecture

This module formalizes the canonical open-conjecture predicates for Bhargava's asymptotic growth
conjecture on the finite-index unital subring counting function `NumberTheory.subringCount n k`
($f_n(k)$), together with unconditional proofs in dimensions $n \in \{0, 1, 2\}$ and the conditional
prime-power specialization.

## Main declarations

* `PaperLib.NumberTheory.bhargavaExponent`, `PaperLib.NumberTheory.bhargavaExponent_of_le_one`,
  `PaperLib.NumberTheory.le_bhargavaExponent`, `PaperLib.NumberTheory.bhargavaExponent_le_iff`,
  `PaperLib.NumberTheory.bhargavaExponent_zero`, `PaperLib.NumberTheory.bhargavaExponent_one`,
  `PaperLib.NumberTheory.bhargavaExponent_two`, `PaperLib.NumberTheory.bhargavaExponent_three`,
  `PaperLib.NumberTheory.bhargavaExponent_four`, `PaperLib.NumberTheory.bhargavaExponent_nine`,
  `PaperLib.NumberTheory.bhargavaExponent_nonneg`,
  `PaperLib.NumberTheory.bhargavaExponent_le_continuous`,
  `PaperLib.NumberTheory.odd_bound_le_bhargavaExponent`,
  `PaperLib.NumberTheory.even_bound_le_bhargavaExponent`.
* `PaperLib.NumberTheory.BhargavaSubringConjectureAt`,
  `PaperLib.NumberTheory.bhargavaSubringConjectureAt_iff`,
  `PaperLib.NumberTheory.bhargavaSubringConjectureAt_iff_exists_const`.
* `PaperLib.NumberTheory.BhargavaSubringConjecture`,
  `PaperLib.NumberTheory.bhargavaSubringConjecture_iff`,
  `PaperLib.NumberTheory.bhargavaSubringConjecture_iff_gt_one`.
* `PaperLib.NumberTheory.bhargavaSubringConjectureAt_zero`,
  `PaperLib.NumberTheory.bhargavaSubringConjectureAt_one`,
  `PaperLib.NumberTheory.bhargavaSubringConjectureAt_two`,
  `PaperLib.NumberTheory.bhargavaSubringConjectureAt_prime_pow_isBigO`.
-/

public section

namespace PaperLib.NumberTheory

open _root_.NumberTheory (subringCount subringCount_one subringCount_zero_dim
  subringCount_one_dim subringCount_two)

section BhargavaConjecture

/-- Conjectural growth exponent `γ(n)` for `subringCount n k`:
`0` for `n ≤ 1`, and `max_{0 ≤ c ≤ n - 1} c * (n - 1 - c) / (n - 1 + c)` for `n ≥ 2`. -/
@[expose] noncomputable def bhargavaExponent (n : ℕ) : ℝ :=
  if hn : n ≤ 1 then 0
  else (Finset.range n).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun c : ℕ ↦ ((c : ℝ) * ((n : ℝ) - 1 - c)) / ((n : ℝ) - 1 + c)

/-- For `n ≤ 1`, `PaperLib.NumberTheory.bhargavaExponent n` equals `0`. -/
theorem bhargavaExponent_of_le_one {n : ℕ} (hn : n ≤ 1) :
    bhargavaExponent n = 0 := by
  simp [bhargavaExponent, hn]

/-- Each Brakenhoff ratio `c * (n - 1 - c) / (n - 1 + c)` with `c < n` is at most
`PaperLib.NumberTheory.bhargavaExponent n` for `2 ≤ n`. -/
theorem le_bhargavaExponent {n c : ℕ} (hn : 2 ≤ n) (hc : c < n) :
    ((c : ℝ) * ((n : ℝ) - 1 - c)) / ((n : ℝ) - 1 + c) ≤ bhargavaExponent n := by
  have hn1 : ¬ n ≤ 1 := by omega
  rw [bhargavaExponent]
  split_ifs
  exact Finset.le_sup'
    (fun c : ℕ ↦ ((c : ℝ) * ((n : ℝ) - 1 - c)) / ((n : ℝ) - 1 + c))
    (Finset.mem_range.mpr hc)

/-- Universal upper-bound characterization of `PaperLib.NumberTheory.bhargavaExponent n`
for `2 ≤ n`. -/
theorem bhargavaExponent_le_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} :
    bhargavaExponent n ≤ x ↔
      ∀ c : ℕ, c < n → ((c : ℝ) * ((n : ℝ) - 1 - c)) / ((n : ℝ) - 1 + c) ≤ x := by
  have hn1 : ¬ n ≤ 1 := by omega
  rw [bhargavaExponent]
  split_ifs
  simpa only [Finset.mem_range] using
    (Finset.sup'_le_iff (H := ⟨0, Finset.mem_range.mpr (by omega)⟩)
      (f := fun c : ℕ ↦ ((c : ℝ) * ((n : ℝ) - 1 - c)) / ((n : ℝ) - 1 + c)) (a := x))

@[simp, grind =]
theorem bhargavaExponent_zero : bhargavaExponent 0 = 0 :=
  bhargavaExponent_of_le_one (by decide)

@[simp, grind =]
theorem bhargavaExponent_one : bhargavaExponent 1 = 0 :=
  bhargavaExponent_of_le_one le_rfl

@[simp, grind =]
theorem bhargavaExponent_two : bhargavaExponent 2 = 0 := by
  refine le_antisymm ?_ ?_
  · rw [bhargavaExponent_le_iff (by decide)]
    intro c hc
    interval_cases c <;> norm_num
  · exact le_trans (by norm_num) (le_bhargavaExponent (n := 2) (c := 0) (by decide) (by decide))

@[simp]
theorem bhargavaExponent_three : bhargavaExponent 3 = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · rw [bhargavaExponent_le_iff (by decide)]
    intro c hc
    interval_cases c <;> norm_num
  · exact le_trans (by norm_num) (le_bhargavaExponent (n := 3) (c := 1) (by decide) (by decide))

@[simp]
theorem bhargavaExponent_four : bhargavaExponent 4 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [bhargavaExponent_le_iff (by decide)]
    intro c hc
    interval_cases c <;> norm_num
  · exact le_trans (by norm_num) (le_bhargavaExponent (n := 4) (c := 1) (by decide) (by decide))

/-- In dimension `n = 9`, the maximum is achieved at `c = 3`, giving `15 / 11 > 4 / 3`. -/
theorem bhargavaExponent_nine : bhargavaExponent 9 = 15 / 11 := by
  refine le_antisymm ?_ ?_
  · rw [bhargavaExponent_le_iff (by decide)]
    intro c hc
    interval_cases c <;> norm_num
  · exact le_trans (by norm_num) (le_bhargavaExponent (n := 9) (c := 3) (by decide) (by decide))

/-- Nonnegativity of `PaperLib.NumberTheory.bhargavaExponent n` for all `n : ℕ`. -/
theorem bhargavaExponent_nonneg (n : ℕ) : 0 ≤ bhargavaExponent n := by
  by_cases hn : n ≤ 1
  · rw [bhargavaExponent_of_le_one hn]
  · have hn2 : 2 ≤ n := by omega
    have h0 := le_bhargavaExponent hn2 (c := 0) (by omega)
    simpa using h0

/-- Continuous upper bound `bhargavaExponent n ≤ (3 - 2 * √2) * (n - 1)` for `1 ≤ n`. -/
theorem bhargavaExponent_le_continuous {n : ℕ} (hn : 1 ≤ n) :
    bhargavaExponent n ≤ (3 - 2 * Real.sqrt 2) * ((n : ℝ) - 1) := by
  by_cases hn1 : n ≤ 1
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    simp [bhargavaExponent_one]
  · have hn2 : 2 ≤ n := by omega
    rw [bhargavaExponent_le_iff hn2]
    intro c hc
    have hcR : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hden : (0 : ℝ) < (n : ℝ) - 1 + c := by linarith
    rw [div_le_iff₀ hden]
    have hring :
        (3 - 2 * Real.sqrt 2) * ((n : ℝ) - 1) * ((n : ℝ) - 1 + c) -
          (c : ℝ) * ((n : ℝ) - 1 - c) =
          ((c : ℝ) - (Real.sqrt 2 - 1) * ((n : ℝ) - 1)) ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    linarith [sq_nonneg ((c : ℝ) - (Real.sqrt 2 - 1) * ((n : ℝ) - 1)), hring]

/-- For odd `n ≥ 1`, evaluating at `c = (n - 1) / 2` gives `(n - 1) / 6 ≤ bhargavaExponent n`. -/
theorem odd_bound_le_bhargavaExponent {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    ((n : ℝ) - 1) / 6 ≤ bhargavaExponent n := by
  by_cases hn1 : n = 1
  · subst hn1; simp [bhargavaExponent_one]
  · rcases hodd with ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    have hn2 : 2 ≤ 2 * k + 1 := by omega
    have hklt : k < 2 * k + 1 := by omega
    have h := le_bhargavaExponent hn2 hklt
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hden : (2 * (k : ℝ) + 1 - 1 + (k : ℝ)) ≠ 0 := by linarith
    have hcast : (((2 * k + 1 : ℕ) : ℝ) - 1) / 6 =
        ((k : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 1 - k)) /
          (((2 * k + 1 : ℕ) : ℝ) - 1 + k) := by
      push_cast
      rw [div_eq_div_iff (by norm_num) hden]
      ring
    linarith [h, hcast]

/-- For even `n ≥ 2`, evaluating at `c = (n - 2) / 2` gives
`(n^2 - 2n) / (6n - 8) ≤ bhargavaExponent n`. -/
theorem even_bound_le_bhargavaExponent {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ((n : ℝ) ^ 2 - 2 * (n : ℝ)) / (6 * (n : ℝ) - 8) ≤ bhargavaExponent n := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hclt : k - 1 < k + k := by omega
  have h := le_bhargavaExponent hn hclt
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hcast : (((k + k : ℕ) : ℝ) ^ 2 - 2 * ((k + k : ℕ) : ℝ)) /
      (6 * ((k + k : ℕ) : ℝ) - 8) =
      (((k - 1 : ℕ) : ℝ) * (((k + k : ℕ) : ℝ) - 1 - ((k - 1 : ℕ) : ℝ))) /
        (((k + k : ℕ) : ℝ) - 1 + ((k - 1 : ℕ) : ℝ)) := by
    rw [hsub]
    push_cast
    have h1 : (6 * ((k : ℝ) + (k : ℝ)) - 8) ≠ 0 := by linarith
    have h2 : ((k : ℝ) + (k : ℝ) - 1 + ((k : ℝ) - 1)) ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]
    ring
  linarith [h, hcast]

/-- **Bhargava's Subring Growth Conjecture at dimension `n`**: for every `ε > 0`,
`subringCount n k = O(k ^ (bhargavaExponent n + ε))` as `k → ∞`. -/
@[expose] def BhargavaSubringConjectureAt (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun k : ℕ ↦ (subringCount n k : ℝ)) =O[Filter.atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (bhargavaExponent n + ε)

/-- Characterization of `PaperLib.NumberTheory.BhargavaSubringConjectureAt`. -/
theorem bhargavaSubringConjectureAt_iff (n : ℕ) :
    BhargavaSubringConjectureAt n ↔
      ∀ ε : ℝ, 0 < ε →
        (fun k : ℕ ↦ (subringCount n k : ℝ)) =O[Filter.atTop]
          fun k : ℕ ↦ (k : ℝ) ^ (bhargavaExponent n + ε) :=
  Iff.rfl

/-- Explicit constant-and-threshold characterization of
`PaperLib.NumberTheory.BhargavaSubringConjectureAt`. -/
theorem bhargavaSubringConjectureAt_iff_exists_const (n : ℕ) :
    BhargavaSubringConjectureAt n ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧
        ∀ k : ℕ, N ≤ k →
          (subringCount n k : ℝ) ≤ C * (k : ℝ) ^ (bhargavaExponent n + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hEv⟩ := (h ε hε).bound
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨N, hN⟩ := hEv
    refine ⟨max C 1, by positivity, max N 1, le_max_right _ _, fun k hk ↦ ?_⟩
    have hCk := hN k (le_trans (le_max_left _ _) hk)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
    have hpow_nonneg : 0 ≤ (k : ℝ) ^ (bhargavaExponent n + ε) :=
      Real.rpow_nonneg (by linarith) _
    rw [Real.norm_natCast, Real.norm_of_nonneg hpow_nonneg] at hCk
    exact le_trans hCk (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nonneg)
  · intro h ε hε
    obtain ⟨C, hC, N, hN1, hbound⟩ := h ε hε
    refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hN1 hk
    have hpow_nonneg : 0 ≤ (k : ℝ) ^ (bhargavaExponent n + ε) :=
      Real.rpow_nonneg (by linarith) _
    rw [Real.norm_natCast, Real.norm_of_nonneg hpow_nonneg]
    exact hbound k hk

/-- **Bhargava's Global Subring Growth Conjecture** for all dimensions `n ≥ 1`. -/
@[expose] def BhargavaSubringConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → BhargavaSubringConjectureAt n

/-- Characterization of `PaperLib.NumberTheory.BhargavaSubringConjecture`. -/
theorem bhargavaSubringConjecture_iff :
    BhargavaSubringConjecture ↔ ∀ n : ℕ, 1 ≤ n → BhargavaSubringConjectureAt n :=
  Iff.rfl

private theorem bhargavaSubringConjectureAt_of_le_one {n : ℕ}
    (hexp : bhargavaExponent n = 0) (hle : ∀ k : ℕ, 1 ≤ k → subringCount n k ≤ 1) :
    BhargavaSubringConjectureAt n := by
  intro ε hε
  refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpow : 1 ≤ (k : ℝ) ^ (bhargavaExponent n + ε) := by
    rw [hexp, zero_add]
    exact Real.one_le_rpow hk1 hε.le
  have hsub : (subringCount n k : ℝ) ≤ 1 := by exact_mod_cast hle k hk
  rw [Real.norm_natCast, Real.norm_of_nonneg (by linarith), one_mul]
  exact le_trans hsub hpow

/-- Unconditional verification of Bhargava's conjecture in dimension `n = 0`. -/
theorem bhargavaSubringConjectureAt_zero : BhargavaSubringConjectureAt 0 :=
  bhargavaSubringConjectureAt_of_le_one bhargavaExponent_zero fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hk1
    · rw [subringCount_one]
    · rw [subringCount_zero_dim hk1]; exact zero_le_one

/-- Unconditional verification of Bhargava's conjecture in dimension `n = 1`. -/
theorem bhargavaSubringConjectureAt_one : BhargavaSubringConjectureAt 1 :=
  bhargavaSubringConjectureAt_of_le_one bhargavaExponent_one fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hk1
    · rw [subringCount_one]
    · rw [subringCount_one_dim hk1]; exact zero_le_one

/-- Unconditional verification of Bhargava's conjecture in dimension `n = 2`. -/
theorem bhargavaSubringConjectureAt_two : BhargavaSubringConjectureAt 2 :=
  bhargavaSubringConjectureAt_of_le_one bhargavaExponent_two fun k hk ↦ by
    rw [subringCount_two hk]

/-- Because `BhargavaSubringConjectureAt 1` holds unconditionally, `BhargavaSubringConjecture`
is equivalent to quantifying over `1 < n`. -/
theorem bhargavaSubringConjecture_iff_gt_one :
    BhargavaSubringConjecture ↔ ∀ n : ℕ, 1 < n → BhargavaSubringConjectureAt n :=
  ⟨fun h n hn ↦ h n hn.le, fun h n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact bhargavaSubringConjectureAt_one
    · exact h n hgt⟩

/-- Conditional prime-power specialization of Bhargava's conjecture: for a fixed prime `p`,
`BhargavaSubringConjectureAt n` implies `subringCount n (p ^ e) =`
`O(p ^ ((bhargavaExponent n + ε) * e))` as `e → ∞`. -/
theorem bhargavaSubringConjectureAt_prime_pow_isBigO {n p : ℕ} (hp : p.Prime)
    (h : BhargavaSubringConjectureAt n) {ε : ℝ} (hε : 0 < ε) :
    (fun e : ℕ ↦ (subringCount n (p ^ e) : ℝ)) =O[Filter.atTop]
      fun e : ℕ ↦ (p : ℝ) ^ ((bhargavaExponent n + ε) * (e : ℝ)) := by
  have hcomp := (h ε hε).comp_tendsto
    (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt : Filter.Tendsto (fun e : ℕ ↦ p ^ e) _ _)
  refine hcomp.congr' Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun e ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg p),
    mul_comm (e : ℝ)]

end BhargavaConjecture

end PaperLib.NumberTheory
