/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Nonnegative Real Inequalities, Dyadic Bands, and Geometric Telescoping

This module collects discrete analytic estimates over `ℝ≥0∞` and `ℝ` tailored for iteration and
dyadic decomposition arguments: a dyadic band covering lemma over `ℝ`, discrete `ℓ²`–`ℓ^q` Hölder
and Cauchy–Schwarz inequalities on finite sets in `ℝ≥0∞`, and an abstract geometric telescoping
induction in `ℝ≥0∞`. All theorems are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Analysis.MeanInequalities.dyadic_band_exists`: dyadic band covering lemma over `ℝ`.
* `PaperLib.Analysis.MeanInequalities.ennreal_finset_l2_le_lq`: discrete Hölder inequality in
  `ℝ≥0∞` from `ℓ²` to `ℓ^q` for `2 ≤ q` and `0 ≤ β`.
* `PaperLib.Analysis.MeanInequalities.ennreal_finset_mul_le_l2`: discrete Cauchy–Schwarz
  inequality on a finite set in `ℝ≥0∞`.
* `PaperLib.Analysis.MeanInequalities.telescoping_geom_induction`: abstract geometric telescoping
  induction in `ℝ≥0∞`.

## References

* D. S. Mitrinović, *Analytic Inequalities* (1970), Grundlehren der mathematischen
  Wissenschaften 165, Springer, doi:10.1007/978-3-642-99970-3.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities* (2nd ed., 1952), Cambridge
  University Press.

## Tags

ENNReal, Hölder inequality, Cauchy-Schwarz, dyadic band, geometric telescoping
-/

public section

open scoped ENNReal

namespace PaperLib.Analysis.MeanInequalities

/-- Dyadic band covering: for every `K : ℕ` and `m a : ℝ` with `a ≤ m`, either
`a ≤ (2 : ℝ) ^ (-(K : ℤ)) * m` or there exists `d : Fin K` such that
`(2 : ℝ) ^ (-((d.val + 1 : ℕ) : ℤ)) * m < a` and `a ≤ (2 : ℝ) ^ (-(d.val : ℤ)) * m`. -/
theorem dyadic_band_exists {K : ℕ} {m a : ℝ} (ha : a ≤ m) :
    a ≤ (2 : ℝ) ^ (-(K : ℤ)) * m ∨
      ∃ d : Fin K, (2 : ℝ) ^ (-((d.val + 1 : ℕ) : ℤ)) * m < a ∧
        a ≤ (2 : ℝ) ^ (-(d.val : ℤ)) * m := by
  induction K with
  | zero =>
    left
    simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_mul] using ha
  | succ K ih =>
    rcases ih with h_le | ⟨d, h_lt, h_le⟩
    · by_cases h_next : a ≤ (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) * m
      · exact Or.inl h_next
      · refine Or.inr ⟨Fin.last K, lt_of_not_ge h_next, ?_⟩
        simpa only [Fin.val_last] using h_le
    · exact Or.inr ⟨d.castSucc, h_lt, h_le⟩

/-- Discrete Hölder inequality on a finite set in `ℝ≥0∞` from `ℓ²` to `ℓ^q` (`2 ≤ q`,
`0 ≤ β`):
`(∑ x ∈ s, a x ^ (2 : ℝ)) ^ β ≤
  ENNReal.ofReal ((s.card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) *
    (∑ x ∈ s, a x ^ q) ^ (2 * β / q)`. -/
theorem ennreal_finset_l2_le_lq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {q β : ℝ} (hq : 2 ≤ q) (hβ : 0 ≤ β) :
    (∑ x ∈ s, a x ^ (2 : ℝ)) ^ β ≤
      ENNReal.ofReal ((s.card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) *
        (∑ x ∈ s, a x ^ q) ^ (2 * β / q) := by
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · have hexp1 : (1 / 2 - 1 / (2 : ℝ)) * (2 * β) = 0 := by ring
    have hexp2 : 2 * β / (2 : ℝ) = β := by ring
    rw [hexp1, hexp2, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  · have hq_pos : 0 < q := by linarith
    have hp : (q / 2).HolderConjugate (q / (q - 2)) := by
      refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
      field_simp [hq_pos.ne', (sub_pos.mpr hq_gt).ne']
      ring
    have hholder := ENNReal.inner_le_Lp_mul_Lq s (fun x ↦ a x ^ (2 : ℝ)) (fun _ ↦ 1) hp
    have hsum_lhs : (∑ x ∈ s, a x ^ (2 : ℝ) * (1 : ℝ≥0∞)) = ∑ x ∈ s, a x ^ (2 : ℝ) := by
      simp only [mul_one]
    have hsum_a :
        (∑ x ∈ s, (a x ^ (2 : ℝ)) ^ (q / 2)) = ∑ x ∈ s, a x ^ q := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← ENNReal.rpow_mul]
      congr 1
      ring
    have hsum_one : (∑ _ ∈ s, (1 : ℝ≥0∞) ^ (q / (q - 2))) = (s.card : ℝ≥0∞) := by
      simp only [ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_lhs, hsum_a, hsum_one] at hholder
    have hpow := ENNReal.rpow_le_rpow hholder hβ
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    have hinv1 : (1 / (q / 2)) * β = 2 * β / q := by
      field_simp [hq_pos.ne']
    have hinv2 : (1 / (q / (q - 2))) * β = (1 / 2 - 1 / q) * (2 * β) := by
      field_simp [hq_pos.ne', (sub_pos.mpr hq_gt).ne']
    rw [hinv1, hinv2] at hpow
    have hcard_eq :
        (s.card : ℝ≥0∞) ^ ((1 / 2 - 1 / q) * (2 * β)) =
          ENNReal.ofReal ((s.card : ℝ) ^ ((1 / 2 - 1 / q) * (2 * β))) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)]
      exact mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq)) (by linarith)
    rw [hcard_eq, mul_comm] at hpow
    exact hpow

/-- Discrete Cauchy–Schwarz inequality on a finite set in `ℝ≥0∞`:
`∑ x ∈ s, a x * b x ≤ (∑ x ∈ s, a x ^ (2 : ℝ)) ^ (1 / 2) * (∑ x ∈ s, b x ^ (2 : ℝ)) ^ (1 / 2)`. -/
theorem ennreal_finset_mul_le_l2 {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0∞) :
    ∑ x ∈ s, a x * b x ≤
      (∑ x ∈ s, a x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
        (∑ x ∈ s, b x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
  ENNReal.inner_le_Lp_mul_Lq s a b Real.HolderConjugate.two_two

/-- Abstract geometric telescoping induction in `ℝ≥0∞`: iterates
`X t ≤ A t * X (t + 1) ^ ((1 : ℝ) / 2) * Y t ^ ((1 : ℝ) / 2)` for `t = 0, ..., s - 1`. -/
theorem telescoping_geom_induction (X Y A : ℕ → ℝ≥0∞) :
    ∀ s : ℕ,
      (∀ t < s, X t ≤ A t * X (t + 1) ^ ((1 : ℝ) / 2) * Y t ^ ((1 : ℝ) / 2)) →
      X 0 ≤ (∏ t ∈ Finset.range s, A t ^ ((2 : ℝ) ^ (-(t : ℝ)))) *
        (∏ t ∈ Finset.range s, Y t ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) *
        X s ^ ((2 : ℝ) ^ (-(s : ℝ))) := by
  intro s hs
  induction s with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, one_mul,
      Nat.cast_zero, neg_zero, Real.rpow_zero, ENNReal.rpow_one, le_refl]
  | succ s ih =>
    have ih_s := ih fun t ht ↦ hs t (Nat.lt_succ_of_lt ht)
    have hstep := hs s (Nat.lt_succ_self s)
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(s : ℝ)) := by positivity
    have hstep_pow := ENNReal.rpow_le_rpow hstep hpow_nonneg
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpow_nonneg,
      ENNReal.mul_rpow_of_nonneg _ _ hpow_nonneg,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hstep_pow
    have hexp_half :
        ((1 : ℝ) / 2) * (2 : ℝ) ^ (-(s : ℝ)) = (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) := by
      have hhalf : (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    rw [hexp_half] at hstep_pow
    calc
      X 0 ≤ (∏ t ∈ Finset.range s, A t ^ ((2 : ℝ) ^ (-(t : ℝ)))) *
          (∏ t ∈ Finset.range s, Y t ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) *
          X s ^ ((2 : ℝ) ^ (-(s : ℝ))) := ih_s
      _ ≤ (∏ t ∈ Finset.range s, A t ^ ((2 : ℝ) ^ (-(t : ℝ)))) *
          (∏ t ∈ Finset.range s, Y t ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) *
          (A s ^ ((2 : ℝ) ^ (-(s : ℝ))) *
            X (s + 1) ^ ((2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ))) *
            Y s ^ ((2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)))) := by
        gcongr
      _ = (∏ t ∈ Finset.range (s + 1), A t ^ ((2 : ℝ) ^ (-(t : ℝ)))) *
          (∏ t ∈ Finset.range (s + 1), Y t ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) *
          X (s + 1) ^ ((2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ))) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        ring

-- Witness for `dyadic_band_exists` at `K = 3`, `m = 8`, `a = 3` (realized at `d = 1`).
example :
    ∃ d : Fin 3, (2 : ℝ) ^ (-((d.val + 1 : ℕ) : ℤ)) * 8 < 3 ∧
      (3 : ℝ) ≤ (2 : ℝ) ^ (-(d.val : ℤ)) * 8 :=
  ⟨⟨1, by omega⟩, by norm_num, by norm_num⟩

-- Equality witness for `ennreal_finset_l2_le_lq` on `{0, 1}` with `a _ = 3`, `q = 4`, `β = 1`.
example :
    (∑ _ ∈ ({0, 1} : Finset ℕ), (3 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 : ℝ) =
      ENNReal.ofReal ((({0, 1} : Finset ℕ).card : ℝ) ^ ((1 / 2 - 1 / 4 : ℝ) * (2 * 1))) *
        (∑ _ ∈ ({0, 1} : Finset ℕ), (3 : ℝ≥0∞) ^ (4 : ℝ)) ^ (2 * 1 / 4 : ℝ) := by
  have h1 : (∑ _ ∈ ({0, 1} : Finset ℕ), (3 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 : ℝ) = 18 := by norm_num
  have h2 : ENNReal.ofReal ((({0, 1} : Finset ℕ).card : ℝ) ^ ((1 / 2 - 1 / 4 : ℝ) * (2 * 1))) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ)) := by
    norm_num
  have h3 : (∑ _ ∈ ({0, 1} : Finset ℕ), (3 : ℝ≥0∞) ^ (4 : ℝ)) ^ (2 * 1 / 4 : ℝ) =
      ENNReal.ofReal ((162 : ℝ) ^ (1 / 2 : ℝ)) := by
    have hsum : (∑ _ ∈ ({0, 1} : Finset ℕ), (3 : ℝ≥0∞) ^ (4 : ℝ)) = ENNReal.ofReal 162 := by
      norm_num
    rw [hsum, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    norm_num
  rw [h1, h2, h3, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

-- Equality witness for `telescoping_geom_induction` at `s = 2`, `X _ = 4`, `A _ = 2`, `Y _ = 1`.
example :
    (4 : ℝ≥0∞) =
      (∏ t ∈ Finset.range 2, (2 : ℝ≥0∞) ^ ((2 : ℝ) ^ (-(t : ℝ)))) *
        (∏ t ∈ Finset.range 2, (1 : ℝ≥0∞) ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) *
        (4 : ℝ≥0∞) ^ ((2 : ℝ) ^ (-(2 : ℝ))) := by
  have hprod1 : (∏ t ∈ Finset.range 2, (1 : ℝ≥0∞) ^ ((2 : ℝ) ^ (-((t + 1 : ℕ) : ℝ)))) = 1 := by
    simp only [ENNReal.one_rpow, Finset.prod_const_one]
  rw [hprod1, mul_one, Finset.prod_range_succ, Finset.prod_range_succ]
  simp only [Finset.range_zero, Finset.prod_empty, one_mul]
  have h4 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 : ℝ) := by norm_num
  rw [h4, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
    ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
  norm_num

end PaperLib.Analysis.MeanInequalities
