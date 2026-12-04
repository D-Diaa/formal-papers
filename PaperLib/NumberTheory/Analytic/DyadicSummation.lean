/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic Interval Partitions of Finite Sums and Block-Count Bounds

Exact dyadic interval decompositions for finite sums over half-open (`Finset.Ioc A B`) and
positive closed (`Finset.Icc A B`) natural-number intervals into half-open dyadic blocks
`Finset.Ico (max ... (2 ^ k)) (min (B + 1) (2 ^ (k + 1)))`, together with logarithmic upper bounds
on the integer logarithm `Nat.log b B` and on the dyadic block count `Nat.log 2 B + 1`. All
results are proved unconditionally under standard Lean axioms in
`namespace PaperLib.NumberTheory.Analytic`.

## Main results

- `PaperLib.NumberTheory.Analytic.sum_Ioc_dyadic_decomp`: exact partition of
  `∑ m ∈ Finset.Ioc A B, f m` into `Nat.log 2 B + 1` pairwise disjoint dyadic blocks over
  `Finset.Ico (max (A + 1) (2 ^ k)) (min (B + 1) (2 ^ (k + 1)))` in any `AddCommMonoid`.
- `PaperLib.NumberTheory.Analytic.sum_Icc_dyadic_decomp`: corresponding dyadic partition of
  `∑ m ∈ Finset.Icc A B, f m` when `1 ≤ A`.
- `PaperLib.NumberTheory.Analytic.nat_log_mul_log_le_log`: base-change inequality
  `(Nat.log b B : ℝ) * Real.log (b : ℝ) ≤ Real.log (B : ℝ)` for `2 ≤ b` and `1 ≤ B`.
- `PaperLib.NumberTheory.Analytic.nat_log_two_add_one_le`: dyadic block-count upper bound
  `(Nat.log 2 B : ℝ) + 1 ≤ 2 * (1 + Real.log (B : ℝ))` for `1 ≤ B`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications 53, Providence, RI, doi:10.1090/coll/053, ISBN 978-0-8218-3633-0.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2007),
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Cambridge,
  doi:10.1017/cbo9780511618314, ISBN 978-0-521-84903-6.

## Tags

dyadic summation, finite sums, integer logarithm, analytic number theory
-/

public section

namespace PaperLib.NumberTheory.Analytic

/-! ### Dyadic Partition of Finite Integer Sums -/

/-- Exact dyadic partition of a finite sum over `Finset.Ioc A B` in an arbitrary commutative monoid:
`∑ m ∈ Finset.Ioc A B, f m` decomposes into `Nat.log 2 B + 1` pairwise disjoint dyadic blocks
`Finset.Ico (max (A + 1) (2 ^ k)) (min (B + 1) (2 ^ (k + 1)))`. Holds unconditionally for all
`A B : ℕ`, including the empty cases `B = 0` and `B ≤ A`. -/
theorem sum_Ioc_dyadic_decomp {α : Type*} [AddCommMonoid α] {A B : ℕ} (f : ℕ → α) :
    ∑ m ∈ Finset.Ioc A B, f m =
      ∑ k ∈ Finset.range (Nat.log 2 B + 1),
        ∑ m ∈ Finset.Ico (max (A + 1) (2 ^ k)) (min (B + 1) (2 ^ (k + 1))), f m := by
  let block : ℕ → Finset ℕ :=
    fun k ↦ Finset.Ico (max (A + 1) (2 ^ k)) (min (B + 1) (2 ^ (k + 1)))
  have hdisj :
      ∀ k₁ ∈ Finset.range (Nat.log 2 B + 1),
        ∀ k₂ ∈ Finset.range (Nat.log 2 B + 1), k₁ ≠ k₂ → Disjoint (block k₁) (block k₂) := by
    intro k₁ _ k₂ _ hk
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [block, Finset.mem_Ico] at hm₁ hm₂
    have hm₁_ub : m < 2 ^ (k₁ + 1) := lt_of_lt_of_le hm₁.2 (min_le_right _ _)
    have hm₁_lb : 2 ^ k₁ ≤ m := le_trans (le_max_right _ _) hm₁.1
    have hm₂_ub : m < 2 ^ (k₂ + 1) := lt_of_lt_of_le hm₂.2 (min_le_right _ _)
    have hm₂_lb : 2 ^ k₂ ≤ m := le_trans (le_max_right _ _) hm₂.1
    rcases lt_or_gt_of_ne hk with hlt | hlt
    · have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hlt
      omega
  have hunion : (Finset.range (Nat.log 2 B + 1)).biUnion block = Finset.Ioc A B := by
    ext m
    simp only [block, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨k, _, hm_lo, hm_hi⟩
      have hA : A + 1 ≤ m := le_trans (le_max_left _ _) hm_lo
      have hB : m < B + 1 := lt_of_lt_of_le hm_hi (min_le_left _ _)
      omega
    · rintro ⟨hmA, hmB⟩
      refine ⟨Nat.log 2 m, Nat.lt_succ_of_le (Nat.log_mono_right hmB), ?_, ?_⟩
      · exact max_le (by omega) (Nat.pow_log_le_self 2 (by omega))
      · exact lt_min (by omega) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) m)
  rw [← hunion, Finset.sum_biUnion hdisj]

/-- Exact dyadic partition of a finite sum over `Finset.Icc A B` for `1 ≤ A` in an arbitrary
commutative monoid. The positivity hypothesis `1 ≤ A` is sharp since `0` lies outside every
dyadic block `[2 ^ k, 2 ^ (k + 1))`. -/
theorem sum_Icc_dyadic_decomp {α : Type*} [AddCommMonoid α] {A B : ℕ} (hA : 1 ≤ A)
    (f : ℕ → α) :
    ∑ m ∈ Finset.Icc A B, f m =
      ∑ k ∈ Finset.range (Nat.log 2 B + 1),
        ∑ m ∈ Finset.Ico (max A (2 ^ k)) (min (B + 1) (2 ^ (k + 1))), f m := by
  have hIcc : Finset.Icc A B = Finset.Ioc (A - 1) B := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hA' : (A - 1) + 1 = A := by omega
  have hdecomp := sum_Ioc_dyadic_decomp (A := A - 1) (B := B) f
  simp only [hA'] at hdecomp
  rw [hIcc, hdecomp]

/-! ### Logarithmic Bounds on Integer Logarithms and Dyadic Block Counts -/

/-- For any base `b ≥ 2` and positive integer `B ≥ 1`, the integer logarithm satisfies
`(Nat.log b B : ℝ) * Real.log (b : ℝ) ≤ Real.log (B : ℝ)`. -/
theorem nat_log_mul_log_le_log {b B : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) :
    (Nat.log b B : ℝ) * Real.log (b : ℝ) ≤ Real.log (B : ℝ) := by
  have hpow : (b : ℝ) ^ Nat.log b B ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self b (by omega)
  have hbpos : (0 : ℝ) < (b : ℝ) ^ Nat.log b B := by positivity
  calc
    (Nat.log b B : ℝ) * Real.log (b : ℝ)
        = Real.log ((b : ℝ) ^ Nat.log b B) := (Real.log_pow (b : ℝ) (Nat.log b B)).symm
    _ ≤ Real.log (B : ℝ) := Real.log_le_log hbpos hpow

/-- Upper bound on the dyadic block count `Nat.log 2 B + 1` in terms of `Real.log (B : ℝ)` for
`1 ≤ B`: `(Nat.log 2 B : ℝ) + 1 ≤ 2 * (1 + Real.log (B : ℝ))`. -/
theorem nat_log_two_add_one_le {B : ℕ} (hB : 1 ≤ B) :
    (Nat.log 2 B : ℝ) + 1 ≤ 2 * (1 + Real.log (B : ℝ)) := by
  have hlog : (Nat.log 2 B : ℝ) * Real.log (2 : ℝ) ≤ Real.log (B : ℝ) :=
    nat_log_mul_log_le_log (b := 2) (le_refl 2) hB
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hmul : (Nat.log 2 B : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 B : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

/-! ### Non-Vacuity and Boundary Examples -/

example :
    ∑ m ∈ Finset.Ioc 2 10, m =
      ∑ k ∈ Finset.range (Nat.log 2 10 + 1),
        ∑ m ∈ Finset.Ico (max (2 + 1) (2 ^ k)) (min (10 + 1) (2 ^ (k + 1))), m :=
  sum_Ioc_dyadic_decomp (A := 2) (B := 10) id

example :
    ∑ m ∈ Finset.Ioc 5 0, m =
      ∑ k ∈ Finset.range (Nat.log 2 0 + 1),
        ∑ m ∈ Finset.Ico (max (5 + 1) (2 ^ k)) (min (0 + 1) (2 ^ (k + 1))), m :=
  sum_Ioc_dyadic_decomp (A := 5) (B := 0) id

example :
    ∑ m ∈ Finset.Icc 1 5, m ^ 2 =
      ∑ k ∈ Finset.range (Nat.log 2 5 + 1),
        ∑ m ∈ Finset.Ico (max 1 (2 ^ k)) (min (5 + 1) (2 ^ (k + 1))), m ^ 2 :=
  sum_Icc_dyadic_decomp (A := 1) (B := 5) (le_refl 1) (fun m ↦ m ^ 2)

example :
    ∑ _m ∈ Finset.Icc 0 1, (1 : ℕ) ≠
      ∑ k ∈ Finset.range (Nat.log 2 1 + 1),
        ∑ _m ∈ Finset.Ico (max 0 (2 ^ k)) (min (1 + 1) (2 ^ (k + 1))), (1 : ℕ) := by
  decide

example : (Nat.log 3 9 : ℝ) * Real.log (3 : ℝ) ≤ Real.log (9 : ℝ) :=
  nat_log_mul_log_le_log (b := 3) (B := 9) (by omega) (by omega)

example : (Nat.log 2 8 : ℝ) + 1 ≤ 2 * (1 + Real.log (8 : ℝ)) :=
  nat_log_two_add_one_le (B := 8) (by omega)

end PaperLib.NumberTheory.Analytic
