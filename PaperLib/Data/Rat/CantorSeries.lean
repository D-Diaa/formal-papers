/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Rat.DyadicUnit
public import PaperLib.Data.Rat.FactorialDigits
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cantor Factorial Series, Finite Factorial Digits, and Rationality Criterion

This module develops telescoping factorial tail bounds, the infinite Cantor series
`∑'_{k > N} k / (k + 1)! = 1 / (N + 1)!`, finite alternating factorial expansions on
`Set.Ioc (0 : ℚ) 1` together with the explicit dyadic support bound from `2 ^ n ∣ (2 * n)!`,
unsigned Cantor mixed-radix digit vectors `PaperLib.IsCantorDigits` on `ℚ`
(`≃ Set.Ico (0 : ℚ) 1`), infinite non-eventually-maximal Cantor sequences `PaperLib.IsCantorSeq`
on `ℝ` (`≃ Set.Ico (0 : ℝ) 1`), and Cantor's criterion characterizing rationality by eventual
vanishing of digits.

## Main definitions

- `PaperLib.IsCantorDigits`, `PaperLib.cantorDigitsEval`, `PaperLib.cantorDigitsEquivUnitIco`:
  finitely supported unsigned Cantor digit vectors `d : ℕ →₀ ℕ` (`∀ k, d k ≤ k`), rational
  evaluation `∑ k, d k / (k + 1)!`, and equivalence with `Set.Ico (0 : ℚ) 1`.
- `PaperLib.IsCantorSeq`, `PaperLib.cantorSeqEval`, `PaperLib.cantorSeqEquivRealIco`:
  infinite non-eventually-maximal Cantor sequences `a : ℕ → ℕ`, real evaluation
  `∑' k, a k / (k + 1)!`, and equivalence with `Set.Ico (0 : ℝ) 1`.

## Main results

- `PaperLib.cantorTail_hasSum`, `PaperLib.cantorFull_hasSum`: exact unconditional sums
  `∑'_{k > N} k / (k + 1)! = 1 / (N + 1)!` and `∑'_{k : ℕ} k / (k + 1)! = 1` in `ℝ`.
- `PaperLib.two_pow_dvd_two_mul_factorial`,
  `PaperLib.forall_mem_factorialDomNeg_of_den_dvd_two_pow`,
  `PaperLib.finiteFactorialExpansion_exists_of_mem_Ioc`: divisibility `2 ^ n ∣ (2 * n)!`, explicit
  dyadic negative-index support bounds, and finite alternating factorial expansions on
  `Set.Ioc (0 : ℚ) 1`.
- `PaperLib.existsUnique_isCantorDigits_of_mem_Ico`,
  `PaperLib.existsUnique_isCantorSeq_of_mem_Ico`: existence and uniqueness of unsigned Cantor
  expansions on `Set.Ico (0 : ℚ) 1` and `Set.Ico (0 : ℝ) 1`.
- `PaperLib.isCantorSeq_eq_rat_iff_eventually_zero`: a valid Cantor sequence evaluates to a
  rational in `[0, 1)` if and only if its digits are eventually zero.

## References

- Georg Cantor (1869), *Über die einfachen Zahlensysteme*, Zeitschrift für Mathematik und Physik
  14, pp. 121–128.
- Oskar Perron (1921), *Irrationalzahlen*, Göschens Lehrbücherei, Walter de Gruyter,
  `doi:10.1515/9783111500393`.
- Ivan Niven (1956), *Irrational Numbers*, Carus Mathematical Monographs, Vol. 11, Mathematical
  Association of America / Wiley, `doi:10.5948/UPO9781614440116`.
- János Galambos (1976), *Representations of Real Numbers by Infinite Series*, Lecture Notes in
  Mathematics, Vol. 502, Springer, `doi:10.1007/BFb0081642`.
-/

public section

namespace PaperLib

open Finset Filter Topology

/-! ### Telescoping factorial tail bounds and Cantor tail series in `ℝ` -/

/-- Telescoping sum over `Finset.Ioc N M` in any characteristic-zero field `K`. -/
theorem sum_Ioc_div_factorial_succ {K : Type*} [Field K] [CharZero K]
    {N M : ℕ} (hNM : N ≤ M) :
    ∑ k ∈ Finset.Ioc N M, (k : K) / ((k + 1).factorial : K) =
      1 / ((N + 1).factorial : K) - 1 / ((M + 1).factorial : K) := by
  have heq : Finset.Ioc N M = Finset.Icc (N + 1) M := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [heq]
  exact Rat.sum_Icc_div_factorial_succ (K := K) (Nat.succ_le_succ hNM)

/-- Telescoping upper bound on finite negative-index tails of `Rat.IsFactorialDigits` in `ℝ`. -/
theorem factorialBasis_telescopingTail_bound {d : ℤ →₀ ℕ} (hd : Rat.IsFactorialDigits d)
    {N M : ℕ} (hNM : N ≤ M) :
    |∑ k ∈ Finset.Ioc N M,
      (d (-(k : ℤ)) : ℝ) * (Rat.factorialBasis (-(k : ℤ)) : ℝ)| ≤
      1 / ((N + 1).factorial : ℝ) - 1 / ((M + 1).factorial : ℝ) := by
  calc
    |∑ k ∈ Finset.Ioc N M, (d (-(k : ℤ)) : ℝ) * (Rat.factorialBasis (-(k : ℤ)) : ℝ)|
      ≤ ∑ k ∈ Finset.Ioc N M,
          |(d (-(k : ℤ)) : ℝ) * (Rat.factorialBasis (-(k : ℤ)) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ioc N M, (k : ℝ) / ((k + 1).factorial : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_pos : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hbasis := Rat.factorialBasis_neg_natCast_of_pos hk_pos
        have hrat := Rat.abs_neg_term_le_div_factorial (hd.apply_neg_le k)
        calc
          |(d (-(k : ℤ)) : ℝ) * (Rat.factorialBasis (-(k : ℤ)) : ℝ)|
            = ((|(d (-(k : ℤ)) : ℚ) *
                ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))| : ℚ) : ℝ) := by
                rw [hbasis]; push_cast; rfl
          _ ≤ (((k : ℚ) / ((k + 1).factorial : ℚ) : ℚ) : ℝ) := by exact_mod_cast hrat
          _ = (k : ℝ) / ((k + 1).factorial : ℝ) := by push_cast; rfl
    _ = 1 / ((N + 1).factorial : ℝ) - 1 / ((M + 1).factorial : ℝ) :=
        sum_Ioc_div_factorial_succ hNM

/-- Strict telescoping upper bound on finite negative-index tails of `Rat.IsFactorialDigits`
in `ℝ`. -/
theorem factorialBasis_telescopingTail_lt {d : ℤ →₀ ℕ} (hd : Rat.IsFactorialDigits d)
    (N M : ℕ) :
    |∑ k ∈ Finset.Ioc N M,
      (d (-(k : ℤ)) : ℝ) * (Rat.factorialBasis (-(k : ℤ)) : ℝ)| <
      1 / ((N + 1).factorial : ℝ) := by
  by_cases hNM : N ≤ M
  · have hpos : (0 : ℝ) < 1 / ((M + 1).factorial : ℝ) := by positivity
    linarith [factorialBasis_telescopingTail_bound hd hNM]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]; positivity

private lemma tendsto_one_div_factorial_add_atTop (N : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((N + n + 1).factorial : ℝ)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ ↦ by positivity) fun n ↦
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : n + 1 ≤ N + n + 1).trans (Nat.self_le_factorial _))

/-- Shifted Cantor tail `HasSum` over `ℕ`. -/
theorem cantorTail_shift_hasSum (N : ℕ) :
    HasSum (fun k : ℕ ↦ ((N + 1 + k : ℕ) : ℝ) / ((N + 2 + k).factorial : ℝ))
      (1 / ((N + 1).factorial : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((N + 1 + k : ℕ) : ℝ) / ((N + 2 + k).factorial : ℝ) =
        1 / ((N + 1).factorial : ℝ) - 1 / ((N + n + 1).factorial : ℝ) := fun n ↦ by
    have hbij : ∑ k ∈ Finset.range n, ((N + 1 + k : ℕ) : ℝ) / ((N + 2 + k).factorial : ℝ) =
        ∑ m ∈ Finset.Ioc N (N + n), (m : ℝ) / ((m + 1).factorial : ℝ) :=
      Finset.sum_bij (fun k _ ↦ N + 1 + k)
        (fun k hk ↦ Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - (N + 1), Finset.mem_range.mpr
          (by have := Finset.mem_Ioc.mp hm; omega), by have := Finset.mem_Ioc.mp hm; omega⟩)
        (fun k _ ↦ by rw [show N + 1 + k + 1 = N + 2 + k by omega])
    rw [hbij, sum_Ioc_div_factorial_succ (Nat.le_add_right N n)]
  simp_rw [hsum]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_factorial_add_atTop N)

/-- The infinite Cantor tail `∑'_{k > N} k / (k + 1)!` has sum `1 / (N + 1)!` in `ℝ`. -/
theorem cantorTail_hasSum (N : ℕ) :
    HasSum (fun k : Set.Ioi N ↦ (k.1 : ℝ) / ((k.1 + 1).factorial : ℝ))
      (1 / ((N + 1).factorial : ℝ)) := by
  let e : ℕ ≃ Set.Ioi N :=
    { toFun := fun k ↦ ⟨N + 1 + k, Set.mem_Ioi.mpr (by omega)⟩
      invFun := fun k ↦ k.1 - (N + 1)
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun k ↦ Subtype.ext (by have hk : N < k.1 := k.2; dsimp; omega) }
  refine (Equiv.hasSum_iff e).mp ?_
  convert cantorTail_shift_hasSum N using 1
  ext k
  change ((N + 1 + k : ℕ) : ℝ) / (((N + 1 + k) + 1).factorial : ℝ) = _
  rw [show N + 1 + k + 1 = N + 2 + k by omega]

/-- Exact value of the infinite Cantor tail `∑'_{k > N} k / (k + 1)!` in `ℝ`. -/
theorem cantorTail_tsum_eq (N : ℕ) :
    (∑' k : Set.Ioi N, (k.1 : ℝ) / ((k.1 + 1).factorial : ℝ)) = 1 / ((N + 1).factorial : ℝ) :=
  (cantorTail_hasSum N).tsum_eq

/-- Indicator form of `cantorTail_hasSum` over `ℕ`. -/
theorem cantorTail_nat_hasSum (N : ℕ) :
    HasSum (fun k : ℕ ↦ if N < k then (k : ℝ) / ((k + 1).factorial : ℝ) else 0)
      (1 / ((N + 1).factorial : ℝ)) := by
  have hind : (fun k : ℕ ↦ if N < k then (k : ℝ) / ((k + 1).factorial : ℝ) else 0) =
      (Set.Ioi N).indicator (fun k : ℕ ↦ (k : ℝ) / ((k + 1).factorial : ℝ)) := by
    ext k; simp [Set.indicator, Set.mem_Ioi]
  rw [hind]; exact hasSum_subtype_iff_indicator.mp (cantorTail_hasSum N)

/-- Indicator form of `cantorTail_tsum_eq` over `ℕ`. -/
theorem cantorTail_nat_tsum_eq (N : ℕ) :
    (∑' k : ℕ, if N < k then (k : ℝ) / ((k + 1).factorial : ℝ) else 0) =
      1 / ((N + 1).factorial : ℝ) :=
  (cantorTail_nat_hasSum N).tsum_eq

/-- Full Cantor series identity `∑'_{k : ℕ} k / (k + 1)! = 1` in `ℝ`. -/
theorem cantorFull_hasSum :
    HasSum (fun k : ℕ ↦ (k : ℝ) / ((k + 1).factorial : ℝ)) 1 := by
  have hfun : (fun k : ℕ ↦ (k : ℝ) / ((k + 1).factorial : ℝ)) =
      fun k : ℕ ↦ if (0 : ℕ) < k then (k : ℝ) / ((k + 1).factorial : ℝ) else 0 := by
    ext k; cases k <;> simp
  rw [hfun]; simpa using cantorTail_nat_hasSum 0

/-- Full Cantor `tsum` identity `∑'_{k : ℕ} k / (k + 1)! = 1` in `ℝ`. -/
theorem cantorFull_tsum_eq :
    (∑' k : ℕ, (k : ℝ) / ((k + 1).factorial : ℝ)) = 1 :=
  cantorFull_hasSum.tsum_eq

/-- Summability of the full Cantor series in `ℝ`. -/
theorem summable_cantorFull :
    Summable (fun k : ℕ ↦ (k : ℝ) / ((k + 1).factorial : ℝ)) :=
  cantorFull_hasSum.summable

/-- Strict tail bound on the infinite series of negative-index terms of a
`Rat.IsFactorialDigits` function in `ℝ`. -/
theorem factorialBasis_tsum_tail_lt {d : ℤ →₀ ℕ} (hd : Rat.IsFactorialDigits d) (N : ℕ) :
    |∑' k : Set.Ioi N, (d (-(k.1 : ℤ)) : ℝ) * (Rat.factorialBasis (-(k.1 : ℤ)) : ℝ)| <
      1 / ((N + 1).factorial : ℝ) := by
  let M : ℕ := max N (Rat.factorialSupportBound d)
  let s : Finset (Set.Ioi N) := (Finset.Ioc N M).subtype (· ∈ Set.Ioi N)
  have hsupp : ∀ k : Set.Ioi N, k ∉ s →
      (d (-(k.1 : ℤ)) : ℝ) * (Rat.factorialBasis (-(k.1 : ℤ)) : ℝ) = 0 := fun k hks ↦ by
    have hgt : M < k.1 := by
      by_contra hle
      exact hks (Finset.mem_subtype.mpr (Finset.mem_Ioc.mpr ⟨k.2, Nat.le_of_not_lt hle⟩))
    have hnot : -(k.1 : ℤ) ∉ d.support := fun hmem ↦ by
      have hkb : k.1 ≤ Rat.factorialSupportBound d := by
        simpa using Rat.natAbs_le_factorialSupportBound hmem
      exact (Nat.lt_of_le_of_lt (le_max_right N _) hgt).not_ge hkb
    simp [Finsupp.notMem_support_iff.mp hnot]
  have htsum :
      (∑' k : Set.Ioi N, (d (-(k.1 : ℤ)) : ℝ) * (Rat.factorialBasis (-(k.1 : ℤ)) : ℝ)) =
        ∑ k ∈ Finset.Ioc N M, (d (-(k : ℤ)) : ℝ) * (Rat.factorialBasis (-(k : ℤ)) : ℝ) := by
    rw [tsum_eq_sum hsupp]
    exact Finset.sum_bij (fun k _ ↦ k.1) (fun k hk ↦ Finset.mem_subtype.mp hk)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ioc.mp hk).1⟩, Finset.mem_subtype.mpr hk, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [htsum]
  exact factorialBasis_telescopingTail_lt hd N M

/-! ### Divisibility and finite alternating factorial expansions -/

/-- Every power of two `2 ^ n` divides `(2 * n)!`. -/
theorem two_pow_dvd_two_mul_factorial (n : ℕ) : 2 ^ n ∣ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (2 * (n + 1)).factorial = (2 * n).factorial * (2 * n + 2) * (2 * n + 1) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hmul, show 2 ^ (n + 1) = 2 ^ n * 2 by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul ih ⟨n + 1, by ring⟩) _

/-- If `q.den ∣ 2 ^ n`, then every negative-index factorial digit of `q` satisfies
`-(max 1 (2 * n) - 1) ≤ t`. -/
theorem forall_mem_factorialDomNeg_of_den_dvd_two_pow {q : ℚ} {n : ℕ} (hdvd : q.den ∣ 2 ^ n) :
    ∀ t ∈ q.factorialDomNeg, -((max 1 (2 * n) - 1 : ℕ) : ℤ) ≤ t :=
  (Rat.den_dvd_factorial_iff_forall_mem_factorialDomNeg (le_max_left 1 (2 * n))).mp
    (hdvd.trans ((two_pow_dvd_two_mul_factorial n).trans
      (Nat.factorial_dvd_factorial (le_max_right 1 (2 * n)))))

private lemma factorialDomPos_subset_singleton_one_of_mem_Ioc {q : ℚ}
    (hq : q ∈ Set.Ioc (0 : ℚ) 1) :
    q.factorialDomPos ⊆ {1} := by
  have hd := Rat.isFactorialDigits_factorialDigits q
  have hneg_lt := Rat.factorialDigitsEvalNeg_lt_one_div_two hd
  have hlt_neg := Rat.neg_two_div_three_lt_factorialDigitsEvalNeg hd
  have hsplit : q = Rat.factorialDigitsEvalNeg q.factorialDigits +
      (Rat.factorialDigitsEvalInt q.factorialDigits : ℚ) := by
    rw [Rat.cast_factorialDigitsEvalInt, ← Rat.factorialDigitsEval_eq_neg_add_pos,
      Rat.factorialDigitsEval_factorialDigits]
  have hz_int : -1 < Rat.factorialDigitsEvalInt q.factorialDigits ∧
      Rat.factorialDigitsEvalInt q.factorialDigits < 2 :=
    ⟨(Int.cast_lt (R := ℚ)).mp (by push_cast; linarith [hq.1]),
     (Int.cast_lt (R := ℚ)).mp (by push_cast; linarith [hq.2])⟩
  rcases (by omega : Rat.factorialDigitsEvalInt q.factorialDigits = 0 ∨
      Rat.factorialDigitsEvalInt q.factorialDigits = 1) with hz0 | hz1
  · rw [Rat.factorialDigitsEvalInt_factorialDigits_eq_zero_iff.mp hz0]; exact Finset.empty_subset _
  · have hsingle_int : Rat.factorialDigitsEvalInt (Finsupp.single (1 : ℤ) 1) = 1 := by
      rw [Rat.factorialDigitsEvalInt_eq_sum_Icc (R := 1)]
      · simp
      · intro t ht _; have := Finset.mem_singleton.mp (Finsupp.support_single_subset ht); omega
    have heq_pos := Rat.eq_pos_of_factorialDigitsEvalInt_eq hd Rat.isFactorialDigits_single_one_one
      (hz1.trans hsingle_int.symm)
    intro t ht
    rw [Rat.mem_factorialDomPos, Rat.mem_factorialDom] at ht
    have hdig := heq_pos t.natAbs (by omega)
    rw [Int.natAbs_of_nonneg ht.2.le] at hdig
    have hne : (Finsupp.single (1 : ℤ) 1) t ≠ 0 := by simpa [← hdig] using ht.1
    rw [Finsupp.single_apply] at hne
    by_cases h1 : (1 : ℤ) = t
    · exact Finset.mem_singleton.mpr h1.symm
    · exact False.elim (hne (ite_eq_right_iff.mpr fun hc ↦ absurd hc h1))

/-- Every `q ∈ Set.Ioc (0 : ℚ) 1` admits a finite alternating factorial expansion whose
nonnegative-index support is contained in `{1}`. -/
theorem finiteFactorialExpansion_exists_of_mem_Ioc {q : ℚ} (hq : q ∈ Set.Ioc (0 : ℚ) 1) :
    ∃ S : ℕ, (∀ t ∈ q.factorialDomNeg, -(S : ℤ) ≤ t) ∧
      q.factorialDomPos ⊆ {1} ∧
      q = (∑ s ∈ Finset.Icc 1 S,
        (q.factorialDigits (-(s : ℤ)) : ℚ) * Rat.factorialBasis (-(s : ℤ))) +
        (q.factorialDigits 1 : ℚ) * Rat.factorialBasis 1 := by
  let S : ℕ := q.den - 1
  have hden : 1 ≤ q.den := q.den_pos
  have hS : ∀ t ∈ q.factorialDomNeg, -(S : ℤ) ≤ t :=
    (Rat.den_dvd_factorial_iff_forall_mem_factorialDomNeg hden).mp
      (Nat.dvd_factorial q.den_pos le_rfl)
  have hpos_sub := factorialDomPos_subset_singleton_one_of_mem_Ioc hq
  refine ⟨S, hS, hpos_sub, ?_⟩
  have hneg_eq : ∑ s ∈ Finset.Icc 1 S,
      (q.factorialDigits (-(s : ℤ)) : ℚ) * ((-1 : ℚ) ^ s / ((s + 1).factorial : ℚ)) =
      ∑ s ∈ Finset.Icc 1 S,
        (q.factorialDigits (-(s : ℤ)) : ℚ) * Rat.factorialBasis (-(s : ℤ)) :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [Rat.factorialBasis_neg_natCast_of_pos (Finset.mem_Icc.mp hs).1]
  have hpos_eq : ∑ t ∈ q.factorialDomPos,
      (q.factorialDigits t : ℚ) * Rat.factorialBasis t =
      (q.factorialDigits 1 : ℚ) * Rat.factorialBasis 1 := by
    by_cases h1 : (1 : ℤ) ∈ q.factorialDomPos
    · rw [Finset.Subset.antisymm hpos_sub (Finset.singleton_subset_iff.mpr h1),
        Finset.sum_singleton]
    · have heq : q.factorialDomPos = ∅ := Finset.eq_empty_of_forall_notMem fun t ht ↦ by
        rcases Finset.mem_singleton.mp (hpos_sub ht) with rfl; exact h1 ht
      have hd1 : q.factorialDigits 1 = 0 := by
        by_contra hne
        exact h1 (Rat.mem_factorialDomPos.mpr ⟨Rat.mem_factorialDom.mpr hne, zero_lt_one⟩)
      rw [heq, Finset.sum_empty, hd1]; simp
  calc
    q = (∑ s ∈ Finset.Icc 1 S,
          (q.factorialDigits (-(s : ℤ)) : ℚ) * ((-1 : ℚ) ^ s / ((s + 1).factorial : ℚ))) +
          ∑ t ∈ q.factorialDomPos, (q.factorialDigits t : ℚ) * Rat.factorialBasis t :=
        Rat.eq_sum_Icc_neg_add_sum_factorialDomPos hS
    _ = _ := by rw [hneg_eq, hpos_eq]

/-- Every `q ∈ Rat.dyadicUnitIoc` admits a finite alternating factorial expansion whose
nonnegative-index support is contained in `{1}`. -/
theorem dyadicUnitIoc_finiteFactorialExpansion_exists {q : ℚ} (hq : q ∈ Rat.dyadicUnitIoc) :
    ∃ S : ℕ, (∀ t ∈ q.factorialDomNeg, -(S : ℤ) ≤ t) ∧
      q.factorialDomPos ⊆ {1} ∧
      q = (∑ s ∈ Finset.Icc 1 S,
        (q.factorialDigits (-(s : ℤ)) : ℚ) * Rat.factorialBasis (-(s : ℤ))) +
        (q.factorialDigits 1 : ℚ) * Rat.factorialBasis 1 := by
  obtain ⟨hq_pos, hq_le, _⟩ := Rat.mem_dyadicUnitIoc_iff_den_dvd_two_pow.mp hq
  exact finiteFactorialExpansion_exists_of_mem_Ioc ⟨hq_pos, hq_le⟩

/-- Every `q ∈ Rat.dyadicUnitOpen` admits a finite alternating factorial expansion whose
nonnegative-index support is contained in `{1}`. -/
theorem dyadicUnit_finiteFactorialExpansion_exists {q : ℚ} (hq : q ∈ Rat.dyadicUnitOpen) :
    ∃ S : ℕ, (∀ t ∈ q.factorialDomNeg, -(S : ℤ) ≤ t) ∧
      q.factorialDomPos ⊆ {1} ∧
      q = (∑ s ∈ Finset.Icc 1 S,
        (q.factorialDigits (-(s : ℤ)) : ℚ) * Rat.factorialBasis (-(s : ℤ))) +
        (q.factorialDigits 1 : ℚ) * Rat.factorialBasis 1 :=
  dyadicUnitIoc_finiteFactorialExpansion_exists (Rat.mem_dyadicUnitIoc_of_mem_dyadicUnitOpen hq)

/-! ### Unsigned Cantor mixed-radix representations on `ℚ` and `ℝ` -/

/-- A finitely supported digit function `d : ℕ →₀ ℕ` is a valid unsigned Cantor factorial
digit vector if `d k ≤ k` for every `k : ℕ` (forcing `d 0 = 0`). -/
def IsCantorDigits (d : ℕ →₀ ℕ) : Prop :=
  ∀ k : ℕ, d k ≤ k

/-- Unfolding equivalence for `IsCantorDigits`. -/
@[grind =]
theorem isCantorDigits_iff (d : ℕ →₀ ℕ) :
    IsCantorDigits d ↔ ∀ k : ℕ, d k ≤ k := Iff.rfl

/-- At index `0`, any valid Cantor digit vector vanishes. -/
theorem IsCantorDigits.apply_zero {d : ℕ →₀ ℕ} (hd : IsCantorDigits d) : d 0 = 0 :=
  Nat.eq_zero_of_le_zero (hd 0)

/-- The zero digit vector satisfies `IsCantorDigits`. -/
theorem isCantorDigits_zero : IsCantorDigits 0 := fun _ ↦ Nat.zero_le _

/-- A single-index digit vector `Finsupp.single k c` satisfies `IsCantorDigits` when `c ≤ k`. -/
theorem isCantorDigits_single {k c : ℕ} (hc : c ≤ k) : IsCantorDigits (Finsupp.single k c) := by
  intro j
  by_cases hj : k = j
  · subst hj; simpa using hc
  · simp [hj]

/-- Rational evaluation `∑ k, d k / (k + 1)!` of a finitely supported Cantor digit vector. -/
def cantorDigitsEval (d : ℕ →₀ ℕ) : ℚ :=
  d.sum fun k c ↦ (c : ℚ) / ((k + 1).factorial : ℚ)

/-- Sum formula for `cantorDigitsEval`. -/
theorem cantorDigitsEval_eq_sum (d : ℕ →₀ ℕ) :
    cantorDigitsEval d = d.sum fun k c ↦ (c : ℚ) / ((k + 1).factorial : ℚ) := by rfl

/-- Evaluation of the zero Cantor digit vector. -/
@[simp, grind =]
theorem cantorDigitsEval_zero : cantorDigitsEval 0 = 0 := by simp [cantorDigitsEval_eq_sum]

/-- Evaluation of a single-index Cantor digit vector. -/
@[simp, grind =]
theorem cantorDigitsEval_single (k c : ℕ) :
    cantorDigitsEval (Finsupp.single k c) = (c : ℚ) / ((k + 1).factorial : ℚ) := by
  simp [cantorDigitsEval_eq_sum, Finsupp.sum_single_index]

/-- Additivity of `cantorDigitsEval`. -/
@[simp, grind =]
theorem cantorDigitsEval_add (d₁ d₂ : ℕ →₀ ℕ) :
    cantorDigitsEval (d₁ + d₂) = cantorDigitsEval d₁ + cantorDigitsEval d₂ := by
  rw [cantorDigitsEval_eq_sum, cantorDigitsEval_eq_sum, cantorDigitsEval_eq_sum]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun k c₁ c₂ ↦ ?_)
  push_cast; ring

/-- `cantorDigitsEval d` is always nonnegative. -/
theorem cantorDigitsEval_nonneg (d : ℕ →₀ ℕ) : 0 ≤ cantorDigitsEval d := by
  rw [cantorDigitsEval_eq_sum, Finsupp.sum]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- Finite interval sum formula for `cantorDigitsEval` when `d 0 = 0` and the support is bounded
above by `M`. -/
theorem cantorDigitsEval_eq_sum_Icc {d : ℕ →₀ ℕ} (hd0 : d 0 = 0) {M : ℕ}
    (hM : ∀ k ∈ d.support, k ≤ M) :
    cantorDigitsEval d = ∑ k ∈ Finset.Icc 1 M, (d k : ℚ) / ((k + 1).factorial : ℚ) := by
  rw [cantorDigitsEval_eq_sum, Finsupp.sum]
  refine Finset.sum_subset ?_ (fun k _ hk_not ↦ by simp [Finsupp.notMem_support_iff.mp hk_not])
  intro k hk
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h ↦ Finsupp.mem_support_iff.mp hk (h ▸ hd0)),
    hM k hk⟩

/-- Every valid Cantor digit vector evaluates strictly below `1`. -/
theorem cantorDigitsEval_lt_one {d : ℕ →₀ ℕ} (hd : IsCantorDigits d) :
    cantorDigitsEval d < 1 := by
  let M : ℕ := d.support.sup id
  rw [cantorDigitsEval_eq_sum_Icc hd.apply_zero (fun k hk ↦ Finset.le_sup (f := id) hk)]
  calc
    ∑ k ∈ Finset.Icc 1 M, (d k : ℚ) / ((k + 1).factorial : ℚ)
      ≤ ∑ k ∈ Finset.Icc 1 M, (k : ℚ) / ((k + 1).factorial : ℚ) :=
        Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (by exact_mod_cast hd k)
          (by positivity)
    _ = 1 - 1 / ((M + 1).factorial : ℚ) := by
        simpa using Rat.sum_Icc_div_factorial_succ (K := ℚ) (a := 1) (b := M) (by omega)
    _ < 1 := sub_lt_self 1 (by positivity)

/-- Every valid Cantor digit vector evaluates inside `Set.Ico (0 : ℚ) 1`. -/
theorem cantorDigitsEval_mem_Ico {d : ℕ →₀ ℕ} (hd : IsCantorDigits d) :
    cantorDigitsEval d ∈ Set.Ico (0 : ℚ) 1 :=
  ⟨cantorDigitsEval_nonneg d, cantorDigitsEval_lt_one hd⟩

private lemma cantorDigitsEval_lt_of_first_diff {d₁ d₂ : ℕ →₀ ℕ}
    (hd₁ : IsCantorDigits d₁) (hd₂ : IsCantorDigits d₂)
    {n : ℕ} (hpre : ∀ k < n, d₁ k = d₂ k) (hdiff : d₁ n < d₂ n) :
    cantorDigitsEval d₁ < cantorDigitsEval d₂ := by
  have hn_pos : 1 ≤ n := by
    by_contra h0; obtain rfl : n = 0 := by omega
    rw [hd₁.apply_zero, hd₂.apply_zero] at hdiff; exact Nat.lt_irrefl 0 hdiff
  let M : ℕ := max n ((d₁.support ∪ d₂.support).sup id)
  have hsplit : ∀ d : ℕ →₀ ℕ, d 0 = 0 → (∀ k ∈ d.support, k ≤ M) →
      cantorDigitsEval d =
        (∑ k ∈ Finset.Icc 1 (n - 1), (d k : ℚ) / ((k + 1).factorial : ℚ)) +
          (d n : ℚ) / ((n + 1).factorial : ℚ) +
          ∑ k ∈ Finset.Ioc n M, (d k : ℚ) / ((k + 1).factorial : ℚ) := by
    intro d hd0 hMd
    rw [cantorDigitsEval_eq_sum_Icc hd0 hMd, show Finset.Icc 1 M = Finset.Icc 1 n ∪ Finset.Ioc n M
        by ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega),
      show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1))
        by ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp; omega)]
    ring
  rw [hsplit d₁ hd₁.apply_zero (fun k hk ↦
        (Finset.le_sup (f := id) (Finset.mem_union_left _ hk)).trans (le_max_right _ _)),
      hsplit d₂ hd₂.apply_zero (fun k hk ↦
        (Finset.le_sup (f := id) (Finset.mem_union_right _ hk)).trans (le_max_right _ _))]
  have hpref : ∑ k ∈ Finset.Icc 1 (n - 1), (d₁ k : ℚ) / ((k + 1).factorial : ℚ) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (d₂ k : ℚ) / ((k + 1).factorial : ℚ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hpre k (by rw [Finset.mem_Icc] at hk; omega)]
  have htail₁ : ∑ k ∈ Finset.Ioc n M, (d₁ k : ℚ) / ((k + 1).factorial : ℚ) <
      1 / ((n + 1).factorial : ℚ) :=
    (Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast hd₁ k) (by positivity)).trans_lt
      ((sum_Ioc_div_factorial_succ (K := ℚ) (le_max_left _ _)).trans_lt
        (sub_lt_self _ (by positivity)))
  have htail₂ : 0 ≤ ∑ k ∈ Finset.Ioc n M, (d₂ k : ℚ) / ((k + 1).factorial : ℚ) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hmid : (d₁ n : ℚ) / ((n + 1).factorial : ℚ) + 1 / ((n + 1).factorial : ℚ) ≤
      (d₂ n : ℚ) / ((n + 1).factorial : ℚ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hdiff)
      (by positivity)
  linarith

/-- Uniqueness of valid `IsCantorDigits` representations on `ℚ`. -/
theorem IsCantorDigits.eq_of_cantorDigitsEval_eq {d₁ d₂ : ℕ →₀ ℕ}
    (hd₁ : IsCantorDigits d₁) (hd₂ : IsCantorDigits d₂)
    (heq : cantorDigitsEval d₁ = cantorDigitsEval d₂) : d₁ = d₂ := by
  by_contra hne
  have hex : ∃ n : ℕ, d₁ n ≠ d₂ n := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  classical
  let n : ℕ := Nat.find hex
  have hpre : ∀ k < n, d₁ k = d₂ k := fun k hk ↦ by by_contra h; exact Nat.find_min hex hk h
  rcases lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hgt
  · exact (cantorDigitsEval_lt_of_first_diff hd₁ hd₂ hpre hlt).ne heq
  · exact (cantorDigitsEval_lt_of_first_diff hd₂ hd₁ (fun k hk ↦ (hpre k hk).symm) hgt).ne heq.symm

private lemma exists_isCantorDigits_div_factorial :
    ∀ (N m : ℕ), m < N.factorial →
      ∃ d : ℕ →₀ ℕ, IsCantorDigits d ∧ (∀ k ∈ d.support, k < N) ∧
        cantorDigitsEval d = (m : ℚ) / (N.factorial : ℚ)
  | 0, m, hm => by
    obtain rfl : m = 0 := Nat.lt_one_iff.mp (by simpa using hm)
    exact ⟨0, isCantorDigits_zero, fun _ hk ↦ False.elim (by simp at hk), by simp⟩
  | N + 1, m, hm => by
    let c : ℕ := m % (N + 1)
    let m' : ℕ := m / (N + 1)
    have hc_le : c ≤ N := Nat.lt_succ_iff.mp (Nat.mod_lt m (Nat.succ_pos N))
    have hm'_lt : m' < N.factorial := by
      have hdiv : (N + 1) * m' ≤ m := Nat.mul_div_le m (N + 1)
      have hfac := Nat.factorial_succ N
      nlinarith
    obtain ⟨d', hd', hsupp', heval'⟩ := exists_isCantorDigits_div_factorial N m' hm'_lt
    have hd'_N : d' N = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ (hsupp' N hmem).false
    refine ⟨d' + Finsupp.single N c, fun k ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · by_cases hk : k = N
      · subst hk; simp [hd'_N, hc_le]
      · simp [Ne.symm hk, hd' k]
    · rcases Finset.mem_union.mp (Finsupp.support_add hk) with hk' | hks
      · exact (hsupp' k hk').trans (Nat.lt_succ_self N)
      · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hks); omega
    · rw [cantorDigitsEval_add, heval', cantorDigitsEval_single, Nat.factorial_succ]
      have hm_eq : (m : ℚ) = (N + 1 : ℚ) * (m' : ℚ) + (c : ℚ) := by
        exact_mod_cast (Nat.div_add_mod m (N + 1)).symm
      push_cast; rw [hm_eq]
      have hN1_ne : ((N : ℚ) + 1) ≠ 0 := by positivity
      have hfac_ne : (N.factorial : ℚ) ≠ 0 := by positivity
      field_simp

/-- Existence of a valid `IsCantorDigits` expansion for every rational in `Set.Ico (0 : ℚ) 1`. -/
theorem exists_isCantorDigits_of_mem_Ico {q : ℚ} (hq : q ∈ Set.Ico (0 : ℚ) 1) :
    ∃ d : ℕ →₀ ℕ, IsCantorDigits d ∧ cantorDigitsEval d = q := by
  let b : ℕ := q.den; let a : ℕ := q.num.toNat
  have hq_eq : (a : ℚ) / (b : ℚ) = q := by
    rw [← Int.cast_natCast a, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.1), Rat.num_div_den]
  have ha_lt_b : a < b := by
    have hlt : ((a : ℚ) / (b : ℚ)) < 1 := hq_eq.symm ▸ hq.2
    exact_mod_cast (div_lt_one (by exact_mod_cast q.den_pos : (0 : ℚ) < b)).mp hlt
  let t : ℕ := b.factorial / b
  have hbt : b * t = b.factorial := Nat.mul_div_cancel' (Nat.dvd_factorial q.den_pos le_rfl)
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ by
    rw [ht0, mul_zero] at hbt; exact (Nat.factorial_pos b).ne' hbt.symm
  obtain ⟨d, hd, _, heval⟩ := exists_isCantorDigits_div_factorial b (a * t)
    (by rw [← hbt]; exact Nat.mul_lt_mul_of_pos_right ha_lt_b ht_pos)
  refine ⟨d, hd, ?_⟩
  rw [heval, ← hq_eq]
  have hfac_cast : (b.factorial : ℚ) = (b : ℚ) * (t : ℚ) := by exact_mod_cast hbt.symm
  have ht_ne : (t : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_mul, hfac_cast]; field_simp

/-- Existence and uniqueness of `IsCantorDigits` for every `q ∈ Set.Ico (0 : ℚ) 1`. -/
theorem existsUnique_isCantorDigits_of_mem_Ico {q : ℚ} (hq : q ∈ Set.Ico (0 : ℚ) 1) :
    ∃! d : ℕ →₀ ℕ, IsCantorDigits d ∧ cantorDigitsEval d = q := by
  obtain ⟨d, hd, hdq⟩ := exists_isCantorDigits_of_mem_Ico hq
  exact ⟨d, ⟨hd, hdq⟩, fun d' ⟨hd', hd'q⟩ ↦ hd'.eq_of_cantorDigitsEval_eq hd (hd'q.trans hdq.symm)⟩

/-- Existence and uniqueness of `IsCantorDigits` for every `q ∈ Rat.dyadicUnitOpen`. -/
theorem existsUnique_isCantorDigits_of_mem_dyadicUnitOpen {q : ℚ} (hq : q ∈ Rat.dyadicUnitOpen) :
    ∃! d : ℕ →₀ ℕ, IsCantorDigits d ∧ cantorDigitsEval d = q :=
  existsUnique_isCantorDigits_of_mem_Ico
    ⟨(Rat.pos_of_mem_dyadicUnitOpen hq).le, Rat.lt_one_of_mem_dyadicUnitOpen hq⟩

/-- Bijectivity of `cantorDigitsEval` from `{d : ℕ →₀ ℕ // IsCantorDigits d}` to
`Set.Ico (0 : ℚ) 1`. -/
theorem cantorDigitsEquivUnitIco_bijective :
    Function.Bijective
      (fun d : {d : ℕ →₀ ℕ // IsCantorDigits d} ↦
        (⟨cantorDigitsEval d.1, cantorDigitsEval_mem_Ico d.2⟩ : Set.Ico (0 : ℚ) 1)) :=
  ⟨fun d₁ d₂ h ↦ Subtype.ext <| d₁.2.eq_of_cantorDigitsEval_eq d₂.2 (congrArg Subtype.val h),
    fun q ↦ by
      obtain ⟨d, hd, hdq⟩ := exists_isCantorDigits_of_mem_Ico q.2
      exact ⟨⟨d, hd⟩, Subtype.ext hdq⟩⟩

/-- Equivalence between `{d : ℕ →₀ ℕ // IsCantorDigits d}` and `Set.Ico (0 : ℚ) 1`. -/
noncomputable def cantorDigitsEquivUnitIco :
    {d : ℕ →₀ ℕ // IsCantorDigits d} ≃ Set.Ico (0 : ℚ) 1 :=
  Equiv.ofBijective _ cantorDigitsEquivUnitIco_bijective

/-- Application formula for `cantorDigitsEquivUnitIco`. -/
@[simp, grind =]
theorem cantorDigitsEquivUnitIco_apply (d : {d : ℕ →₀ ℕ // IsCantorDigits d}) :
    (cantorDigitsEquivUnitIco d : ℚ) = cantorDigitsEval d.1 := by rfl

/-- Evaluation formula for the inverse of `cantorDigitsEquivUnitIco`. -/
@[simp, grind =]
theorem cantorDigitsEval_cantorDigitsEquivUnitIco_symm (q : Set.Ico (0 : ℚ) 1) :
    cantorDigitsEval (cantorDigitsEquivUnitIco.symm q).1 = (q : ℚ) :=
  congrArg Subtype.val (cantorDigitsEquivUnitIco.apply_symm_apply q)

/-- An infinite sequence `a : ℕ → ℕ` is a valid non-eventually-maximal Cantor factorial
sequence if `a k ≤ k` for every `k` and `a k < k` occurs infinitely often. -/
def IsCantorSeq (a : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, a k ≤ k) ∧ ∀ N : ℕ, ∃ k, N ≤ k ∧ a k < k

/-- Unfolding equivalence for `IsCantorSeq`. -/
@[grind =]
theorem isCantorSeq_iff (a : ℕ → ℕ) :
    IsCantorSeq a ↔ (∀ k : ℕ, a k ≤ k) ∧ ∀ N : ℕ, ∃ k, N ≤ k ∧ a k < k := Iff.rfl

/-- At index `0`, any valid Cantor sequence vanishes. -/
theorem IsCantorSeq.apply_zero {a : ℕ → ℕ} (ha : IsCantorSeq a) : a 0 = 0 :=
  Nat.eq_zero_of_le_zero (ha.1 0)

/-- Real evaluation `∑' k, a k / (k + 1)!` of a Cantor sequence. -/
noncomputable def cantorSeqEval (a : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (a k : ℝ) / ((k + 1).factorial : ℝ)

/-- Infinite sum formula for `cantorSeqEval`. -/
theorem cantorSeqEval_eq_tsum (a : ℕ → ℕ) :
    cantorSeqEval a = ∑' k : ℕ, (a k : ℝ) / ((k + 1).factorial : ℝ) := by rfl

/-- Evaluation of the constant zero Cantor sequence. -/
@[simp, grind =]
theorem cantorSeqEval_zero : cantorSeqEval (fun _ ↦ 0) = 0 := by simp [cantorSeqEval_eq_tsum]

/-- Summability of the Cantor series for any sequence bounded by `a k ≤ k`. -/
theorem summable_cantorSeq_of_le {a : ℕ → ℕ} (ha : ∀ k : ℕ, a k ≤ k) :
    Summable fun k : ℕ ↦ (a k : ℝ) / ((k + 1).factorial : ℝ) :=
  summable_cantorFull.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
    div_le_div_of_nonneg_right (by exact_mod_cast ha k) (by positivity)

/-- `HasSum` witness for `cantorSeqEval a` when `∀ k, a k ≤ k`. -/
theorem hasSum_cantorSeqEval_of_le {a : ℕ → ℕ} (ha : ∀ k : ℕ, a k ≤ k) :
    HasSum (fun k : ℕ ↦ (a k : ℝ) / ((k + 1).factorial : ℝ)) (cantorSeqEval a) :=
  (summable_cantorSeq_of_le ha).hasSum

/-- `cantorSeqEval a` is always nonnegative. -/
theorem cantorSeqEval_nonneg (a : ℕ → ℕ) : 0 ≤ cantorSeqEval a := by
  rw [cantorSeqEval_eq_tsum]; exact tsum_nonneg fun _ ↦ by positivity

/-- Upper bound `cantorSeqEval a ≤ 1` when `∀ k, a k ≤ k`. -/
theorem cantorSeqEval_le_one_of_le {a : ℕ → ℕ} (ha : ∀ k : ℕ, a k ≤ k) :
    cantorSeqEval a ≤ 1 := by
  rw [cantorSeqEval_eq_tsum, ← cantorFull_tsum_eq]
  exact (summable_cantorSeq_of_le ha).tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_right (by exact_mod_cast ha k) (by positivity))
    summable_cantorFull

/-- Strict upper bound `cantorSeqEval a < 1` for every non-eventually-maximal Cantor sequence. -/
theorem cantorSeqEval_lt_one {a : ℕ → ℕ} (ha : IsCantorSeq a) : cantorSeqEval a < 1 := by
  obtain ⟨k₀, _, hk₀⟩ := ha.2 0
  rw [cantorSeqEval_eq_tsum, ← cantorFull_tsum_eq]
  exact Summable.tsum_lt_tsum_of_nonneg (i := k₀) (fun _ ↦ by positivity)
    (fun k ↦ div_le_div_of_nonneg_right (by exact_mod_cast ha.1 k) (by positivity))
    (div_lt_div_of_pos_right (by exact_mod_cast hk₀) (by positivity)) summable_cantorFull

/-- Every `IsCantorSeq` evaluates inside `Set.Ico (0 : ℝ) 1`. -/
theorem cantorSeqEval_mem_Ico {a : ℕ → ℕ} (ha : IsCantorSeq a) :
    cantorSeqEval a ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨cantorSeqEval_nonneg a, cantorSeqEval_lt_one ha⟩

/-- Every valid finitely supported `IsCantorDigits` vector defines a valid `IsCantorSeq`. -/
theorem IsCantorDigits.isCantorSeq {d : ℕ →₀ ℕ} (hd : IsCantorDigits d) : IsCantorSeq d := by
  refine ⟨hd, fun N ↦ ?_⟩
  let M : ℕ := max (N + 1) (d.support.sup id + 1)
  have hnot : M ∉ d.support := fun hmem ↦ ((Finset.le_sup (f := id) hmem).trans_lt
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))).false
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.succ_pos N) (le_max_left _ _)
  exact ⟨M, (Nat.le_succ N).trans (le_max_left _ _),
    by simpa [Finsupp.notMem_support_iff.mp hnot] using hM_pos⟩

/-- Coercing a finitely supported `d : ℕ →₀ ℕ` to `ℕ → ℕ` preserves Cantor evaluation. -/
theorem cantorSeqEval_coe_finsupp (d : ℕ →₀ ℕ) :
    cantorSeqEval (d : ℕ → ℕ) = (cantorDigitsEval d : ℝ) := by
  have hsupp : ∀ k : ℕ, k ∉ d.support → (d k : ℝ) / ((k + 1).factorial : ℝ) = 0 :=
    fun k hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]
  rw [cantorSeqEval_eq_tsum, tsum_eq_sum hsupp, cantorDigitsEval_eq_sum, Finsupp.sum]
  push_cast; rfl

private lemma cantorSeqEval_lt_of_first_diff {a b : ℕ → ℕ}
    (ha : IsCantorSeq a) (hb : IsCantorSeq b)
    {n : ℕ} (hpre : ∀ k < n, a k = b k) (hdiff : a n < b n) :
    cantorSeqEval a < cantorSeqEval b := by
  obtain ⟨k₀, hnk₀, hk₀⟩ := ha.2 (n + 1)
  have htail_lt : (∑' k : ℕ, (a (k + (n + 1)) : ℝ) / ((k + (n + 1) + 1).factorial : ℝ)) <
      1 / ((n + 1).factorial : ℝ) := by
    rw [← (cantorTail_shift_hasSum n).tsum_eq]
    refine Summable.tsum_lt_tsum_of_nonneg (i := k₀ - (n + 1)) (fun _ ↦ by positivity)
      (fun k ↦ ?_) ?_ (cantorTail_shift_hasSum n).summable
    · rw [show k + (n + 1) + 1 = n + 2 + k by omega, show n + 1 + k = k + (n + 1) by omega]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ha.1 _) (by positivity)
    · rw [show k₀ - (n + 1) + (n + 1) + 1 = n + 2 + (k₀ - (n + 1)) by omega,
        show k₀ - (n + 1) + (n + 1) = k₀ by omega, show n + 1 + (k₀ - (n + 1)) = k₀ by omega]
      exact div_lt_div_of_pos_right (by exact_mod_cast hk₀) (by positivity)
  have ha_split : cantorSeqEval a =
      (∑ k ∈ Finset.range (n + 1), (a k : ℝ) / ((k + 1).factorial : ℝ)) +
        ∑' k : ℕ, (a (k + (n + 1)) : ℝ) / ((k + (n + 1) + 1).factorial : ℝ) := by
    rw [cantorSeqEval_eq_tsum, ← (summable_cantorSeq_of_le ha.1).sum_add_tsum_nat_add (n + 1)]
  have hb_ge : (∑ k ∈ Finset.range (n + 1), (b k : ℝ) / ((k + 1).factorial : ℝ)) ≤
      cantorSeqEval b := by
    rw [cantorSeqEval_eq_tsum]
    exact (summable_cantorSeq_of_le hb.1).sum_le_tsum (Finset.range (n + 1))
      (fun _ _ ↦ by positivity)
  have hpre_eq : ∑ k ∈ Finset.range n, (a k : ℝ) / ((k + 1).factorial : ℝ) =
      ∑ k ∈ Finset.range n, (b k : ℝ) / ((k + 1).factorial : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hpre k (Finset.mem_range.mp hk)]
  have hmid : (a n : ℝ) / ((n + 1).factorial : ℝ) + 1 / ((n + 1).factorial : ℝ) ≤
      (b n : ℝ) / ((n + 1).factorial : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hdiff)
      (by positivity)
  rw [Finset.sum_range_succ] at ha_split hb_ge; linarith

/-- Uniqueness of non-eventually-maximal `IsCantorSeq` representations on `ℝ`. -/
theorem IsCantorSeq.eq_of_cantorSeqEval_eq {a b : ℕ → ℕ}
    (ha : IsCantorSeq a) (hb : IsCantorSeq b)
    (heq : cantorSeqEval a = cantorSeqEval b) : a = b := by
  by_contra hne
  have hex : ∃ n : ℕ, a n ≠ b n := by by_contra hall; push Not at hall; exact hne (funext hall)
  classical
  let n : ℕ := Nat.find hex
  have hpre : ∀ k < n, a k = b k := fun k hk ↦ by by_contra h; exact Nat.find_min hex hk h
  rcases lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hgt
  · exact (cantorSeqEval_lt_of_first_diff ha hb hpre hlt).ne heq
  · exact (cantorSeqEval_lt_of_first_diff hb ha (fun k hk ↦ (hpre k hk).symm) hgt).ne heq.symm

private noncomputable def cantorRemAux (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => ((k + 2 : ℕ) : ℝ) * cantorRemAux x k -
      (⌊((k + 2 : ℕ) : ℝ) * cantorRemAux x k⌋.toNat : ℝ)

private noncomputable def cantorSeqDigitAux (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ⌊((k + 2 : ℕ) : ℝ) * cantorRemAux x k⌋.toNat

private lemma cantorRemAux_mem_Ico (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∀ k : ℕ, cantorRemAux x k ∈ Set.Ico (0 : ℝ) 1
  | 0 => hx
  | k + 1 => by
    have hk := cantorRemAux_mem_Ico x hx k
    let y : ℝ := ((k + 2 : ℕ) : ℝ) * cantorRemAux x k
    have htoNat : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (by positivity) hk.1))
    change y - (⌊y⌋.toNat : ℝ) ∈ Set.Ico (0 : ℝ) 1; rw [htoNat]
    exact ⟨sub_nonneg.mpr (Int.floor_le y), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)⟩

private lemma cantorSeqDigitAux_le (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∀ k : ℕ, cantorSeqDigitAux x k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    let y : ℝ := ((k + 2 : ℕ) : ℝ) * cantorRemAux x k
    have hy_lt : y < ((k + 2 : ℕ) : ℝ) := by
      simpa [y] using mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < (k + 2 : ℕ))
        (cantorRemAux_mem_Ico x hx k).2
    have := Int.floor_lt.mpr (by exact_mod_cast hy_lt)
    change ⌊y⌋.toNat ≤ k + 1; omega

private lemma cantorSeqDigitAux_telescoping (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.Icc 1 N, (cantorSeqDigitAux x k : ℝ) / ((k + 1).factorial : ℝ)) +
        cantorRemAux x N / ((N + 1).factorial : ℝ) = x
  | 0 => by simp [cantorRemAux]
  | N + 1 => by
    have ih := cantorSeqDigitAux_telescoping x hx N
    let y : ℝ := ((N + 2 : ℕ) : ℝ) * cantorRemAux x N
    have hstep_sum :
        ∑ k ∈ Finset.Icc 1 (N + 1), (cantorSeqDigitAux x k : ℝ) / ((k + 1).factorial : ℝ) =
          (∑ k ∈ Finset.Icc 1 N, (cantorSeqDigitAux x k : ℝ) / ((k + 1).factorial : ℝ)) +
            (cantorSeqDigitAux x (N + 1) : ℝ) / ((N + 2).factorial : ℝ) := by
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N)
          by ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    have hstep_rem : (cantorSeqDigitAux x (N + 1) : ℝ) / ((N + 2).factorial : ℝ) +
        cantorRemAux x (N + 1) / ((N + 2).factorial : ℝ) =
        cantorRemAux x N / ((N + 1).factorial : ℝ) := by
      change (⌊y⌋.toNat : ℝ) / ((N + 2).factorial : ℝ) +
          (y - (⌊y⌋.toNat : ℝ)) / ((N + 2).factorial : ℝ) =
        cantorRemAux x N / ((N + 1).factorial : ℝ)
      rw [← add_div, add_sub_cancel]
      have hfac : ((N + 2).factorial : ℝ) = ((N + 2 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hN2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac1 : ((N + 1).factorial : ℝ) ≠ 0 := by positivity
      dsimp [y]; rw [hfac]; field_simp
    linarith

/-- Existence of a valid non-eventually-maximal `IsCantorSeq` expansion for every
`x ∈ Set.Ico (0 : ℝ) 1`. -/
theorem exists_isCantorSeq_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ a : ℕ → ℕ, IsCantorSeq a ∧ cantorSeqEval a = x := by
  have ha_le : ∀ k : ℕ, cantorSeqDigitAux x k ≤ k := cantorSeqDigitAux_le x hx
  have ha_nonmax : ∀ N₀ : ℕ, ∃ k, N₀ ≤ k ∧ cantorSeqDigitAux x k < k := by
    intro N₀; by_contra hmax; push Not at hmax
    let N : ℕ := max N₀ 1; have hrem_N := cantorRemAux_mem_Ico x hx N
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (((N + 1).factorial : ℝ) / (1 - cantorRemAux x N))
    let M : ℕ := max N M₀; have hNM : N ≤ M := le_max_left N M₀
    have h1M_lt : 1 / ((M + 1 : ℕ) : ℝ) < (1 - cantorRemAux x N) / ((N + 1).factorial : ℝ) := by
      have h1 : 0 < 1 - cantorRemAux x N := sub_pos.mpr hrem_N.2
      have hM_gt : ((N + 1).factorial : ℝ) / (1 - cantorRemAux x N) < (M + 1 : ℝ) :=
        hM₀.trans_le (by exact_mod_cast (le_max_right N M₀).trans (Nat.le_succ M))
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h4 := (div_lt_iff₀ h1).mp hM_gt; push_cast; linarith
    have hsplitM : ∑ k ∈ Finset.Icc 1 M, (cantorSeqDigitAux x k : ℝ) / ((k + 1).factorial : ℝ) =
        (∑ k ∈ Finset.Icc 1 N, (cantorSeqDigitAux x k : ℝ) / ((k + 1).factorial : ℝ)) +
          ∑ k ∈ Finset.Ioc N M, (k : ℝ) / ((k + 1).factorial : ℝ) := by
      rw [show Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ioc N M
          by ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [le_antisymm (ha_le k) (hmax k ((le_max_left N₀ 1).trans (Finset.mem_Ioc.mp hk).1.le))]
    have htN := cantorSeqDigitAux_telescoping x hx N
    have htM := cantorSeqDigitAux_telescoping x hx M
    have hsum_ioc := sum_Ioc_div_factorial_succ (K := ℝ) hNM
    have hrem_M := cantorRemAux_mem_Ico x hx M
    have hdiff_N : (1 - cantorRemAux x N) / ((N + 1).factorial : ℝ) =
        1 / ((N + 1).factorial : ℝ) - cantorRemAux x N / ((N + 1).factorial : ℝ) := by ring
    have hdiff_M : (1 - cantorRemAux x M) / ((M + 1).factorial : ℝ) =
        1 / ((M + 1).factorial : ℝ) - cantorRemAux x M / ((M + 1).factorial : ℝ) := by ring
    have hle_M : (1 - cantorRemAux x M) / ((M + 1).factorial : ℝ) ≤
        1 / ((M + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [hrem_M.1]) (by positivity)
    have hM_fac_le : 1 / ((M + 1).factorial : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.self_le_factorial (M + 1))
    linarith
  have ha_hasSum :
      HasSum (fun k : ℕ ↦ (cantorSeqDigitAux x k : ℝ) / ((k + 1).factorial : ℝ)) x := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    have hrange : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1), (cantorSeqDigitAux x k : ℝ) / ((k + 1).factorial : ℝ) =
          x - cantorRemAux x N / ((N + 1).factorial : ℝ) := fun N ↦ by
      rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N)
          by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
      have h0 : cantorSeqDigitAux x 0 = 0 := rfl
      rw [h0]; simp only [Nat.cast_zero, zero_div, zero_add]
      linarith [cantorSeqDigitAux_telescoping x hx N]
    have hrem_zero : Tendsto (fun N : ℕ ↦ cantorRemAux x N / ((N + 1).factorial : ℝ))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun N ↦ div_nonneg (cantorRemAux_mem_Ico x hx N).1 (by positivity)) fun N ↦
        (div_le_div_of_nonneg_right (cantorRemAux_mem_Ico x hx N).2.le (by positivity)).trans
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.self_le_factorial (N + 1)))
    exact (tendsto_add_atTop_iff_nat 1).mp <| by
      simp_rw [hrange]; simpa using tendsto_const_nhds.sub hrem_zero
  exact ⟨cantorSeqDigitAux x, ⟨ha_le, ha_nonmax⟩, ha_hasSum.tsum_eq⟩

/-- Existence and uniqueness of non-eventually-maximal `IsCantorSeq` expansion for every
`x ∈ Set.Ico (0 : ℝ) 1`. -/
theorem existsUnique_isCantorSeq_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃! a : ℕ → ℕ, IsCantorSeq a ∧ cantorSeqEval a = x := by
  obtain ⟨a, ha, hax⟩ := exists_isCantorSeq_of_mem_Ico hx
  exact ⟨a, ⟨ha, hax⟩, fun b ⟨hb, hbx⟩ ↦ hb.eq_of_cantorSeqEval_eq ha (hbx.trans hax.symm)⟩

/-- Existence and uniqueness of non-eventually-maximal `IsCantorSeq` expansion for every
`q ∈ Rat.dyadicUnitOpen`. -/
theorem existsUnique_isCantorSeq_of_mem_dyadicUnitOpen {q : ℚ} (hq : q ∈ Rat.dyadicUnitOpen) :
    ∃! a : ℕ → ℕ, IsCantorSeq a ∧ cantorSeqEval a = (q : ℝ) :=
  existsUnique_isCantorSeq_of_mem_Ico
    ⟨by exact_mod_cast (Rat.pos_of_mem_dyadicUnitOpen hq).le,
      by exact_mod_cast Rat.lt_one_of_mem_dyadicUnitOpen hq⟩

/-- Cantor's rationality criterion: a valid Cantor sequence `a` evaluates to a rational number in
`[0, 1)` if and only if `a` is eventually zero. -/
theorem isCantorSeq_eq_rat_iff_eventually_zero {a : ℕ → ℕ} (ha : IsCantorSeq a) :
    (∃ q ∈ Set.Ico (0 : ℚ) 1, cantorSeqEval a = (q : ℝ)) ↔ ∀ᶠ k in atTop, a k = 0 := by
  constructor
  · rintro ⟨q, hq, heval⟩
    obtain ⟨d, hd, hdq⟩ := exists_isCantorDigits_of_mem_Ico hq
    have ha_eq : a = d := ha.eq_of_cantorSeqEval_eq hd.isCantorSeq
      (by rw [heval, cantorSeqEval_coe_finsupp, hdq])
    rw [ha_eq, eventually_atTop]
    refine ⟨d.support.sup id + 1, fun k hk ↦ Finsupp.notMem_support_iff.mp fun hmem ↦ ?_⟩
    have hle : k ≤ d.support.sup id := Finset.le_sup (f := id) hmem
    omega
  · intro hev
    rw [eventually_atTop] at hev; obtain ⟨N, hN⟩ := hev
    let d : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range N) a fun k hk ↦
      Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hk (hN k hge))
    have hd_coe : (d : ℕ → ℕ) = a := by ext k; simp [d]
    have hd : IsCantorDigits d := fun k ↦ by simpa [hd_coe] using ha.1 k
    exact ⟨cantorDigitsEval d, cantorDigitsEval_mem_Ico hd,
      by rw [← cantorSeqEval_coe_finsupp, hd_coe]⟩

/-- Bijectivity of `cantorSeqEval` from `{a : ℕ → ℕ // IsCantorSeq a}` to `Set.Ico (0 : ℝ) 1`. -/
theorem cantorSeqEquivRealIco_bijective :
    Function.Bijective
      (fun a : {a : ℕ → ℕ // IsCantorSeq a} ↦
        (⟨cantorSeqEval a.1, cantorSeqEval_mem_Ico a.2⟩ : Set.Ico (0 : ℝ) 1)) :=
  ⟨fun a₁ a₂ h ↦ Subtype.ext <| a₁.2.eq_of_cantorSeqEval_eq a₂.2 (congrArg Subtype.val h),
    fun x ↦ by
      obtain ⟨a, ha, hax⟩ := exists_isCantorSeq_of_mem_Ico x.2
      exact ⟨⟨a, ha⟩, Subtype.ext hax⟩⟩

/-- Equivalence between valid Cantor sequences `{a : ℕ → ℕ // IsCantorSeq a}` and
`Set.Ico (0 : ℝ) 1`. -/
noncomputable def cantorSeqEquivRealIco :
    {a : ℕ → ℕ // IsCantorSeq a} ≃ Set.Ico (0 : ℝ) 1 :=
  Equiv.ofBijective _ cantorSeqEquivRealIco_bijective

/-- Application formula for `cantorSeqEquivRealIco`. -/
@[simp, grind =]
theorem cantorSeqEquivRealIco_apply (a : {a : ℕ → ℕ // IsCantorSeq a}) :
    (cantorSeqEquivRealIco a : ℝ) = cantorSeqEval a.1 := by rfl

/-- Evaluation formula for the inverse of `cantorSeqEquivRealIco`. -/
@[simp, grind =]
theorem cantorSeqEval_cantorSeqEquivRealIco_symm (x : Set.Ico (0 : ℝ) 1) :
    cantorSeqEval (cantorSeqEquivRealIco.symm x).1 = (x : ℝ) :=
  congrArg Subtype.val (cantorSeqEquivRealIco.apply_symm_apply x)

/-! ### Nontriviality instances and sharpness of digit hypotheses -/

/-- Existence of a nonzero finitely supported valid Cantor digit vector. -/
theorem exists_isCantorDigits : ∃ d : ℕ →₀ ℕ, d ≠ 0 ∧ IsCantorDigits d := by
  let d : ℕ →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 3 1
  refine ⟨d, fun h0 ↦ ?_, fun k ↦ ?_⟩
  · have h2 : d 2 = 0 := congrFun (congrArg DFunLike.coe h0) 2; simp [d] at h2
  · rcases eq_or_ne k 2 with rfl | h2
    · simp [d]
    · rcases eq_or_ne k 3 with rfl | h3
      · simp [d]
      · simp [d, Ne.symm h2, Ne.symm h3]

/-- Nontriviality instance on `{d : ℕ →₀ ℕ // IsCantorDigits d}`. -/
instance instNontrivialSubtypeIsCantorDigits :
    Nontrivial {d : ℕ →₀ ℕ // IsCantorDigits d} := by
  obtain ⟨d, hne, hd⟩ := exists_isCantorDigits
  exact ⟨⟨0, isCantorDigits_zero⟩, ⟨d, hd⟩, fun h ↦ hne (congrArg Subtype.val h).symm⟩

/-- Sharpness of the bound `d k ≤ k` for uniqueness of `cantorDigitsEval`: dropping `IsCantorDigits`
admits distinct finitely supported vectors with equal rational evaluation. -/
theorem exists_ne_cantorDigitsEval_eq_of_not_isCantorDigits :
    ∃ d₁ d₂ : ℕ →₀ ℕ,
      IsCantorDigits d₁ ∧ ¬ IsCantorDigits d₂ ∧ d₁ ≠ d₂ ∧
        cantorDigitsEval d₁ = cantorDigitsEval d₂ := by
  let d₁ : ℕ →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 3 1
  let d₂ : ℕ →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 3 5
  have hd₁ : IsCantorDigits d₁ := fun k ↦ by
    rcases eq_or_ne k 2 with rfl | h2
    · simp [d₁]
    · rcases eq_or_ne k 3 with rfl | h3
      · simp [d₁]
      · simp [d₁, Ne.symm h2, Ne.symm h3]
  have hd₂ : ¬ IsCantorDigits d₂ := fun h ↦ by have h3 := h 3; simp [d₂] at h3
  have hne : d₁ ≠ d₂ := fun heq ↦ by
    have h3 : d₁ 3 = d₂ 3 := congrFun (congrArg DFunLike.coe heq) 3
    simp [d₁, d₂] at h3
  have hv₁ : cantorDigitsEval d₁ = 3 / 8 := by
    dsimp [d₁]; rw [cantorDigitsEval_add, cantorDigitsEval_single, cantorDigitsEval_single]
    norm_num [Nat.factorial]
  have hv₂ : cantorDigitsEval d₂ = 3 / 8 := by
    dsimp [d₂]; rw [cantorDigitsEval_add, cantorDigitsEval_single, cantorDigitsEval_single]
    norm_num [Nat.factorial]
  exact ⟨d₁, d₂, hd₁, hd₂, hne, hv₁.trans hv₂.symm⟩

/-- Nontriviality instance on `{a : ℕ → ℕ // IsCantorSeq a}`. -/
instance instNontrivialSubtypeIsCantorSeq : Nontrivial {a : ℕ → ℕ // IsCantorSeq a} := by
  let a₀ : ℕ → ℕ := fun _ ↦ 0
  let a₁ : ℕ → ℕ := fun k ↦ if k = 1 then 1 else 0
  have ha₁ : IsCantorSeq a₁ :=
    ⟨fun k ↦ by dsimp [a₁]; split_ifs with h; exacts [h ▸ le_rfl, Nat.zero_le k],
     fun N ↦ ⟨max N 2, le_max_left N 2, by dsimp [a₁]; simp [show max N 2 ≠ 1 by omega]⟩⟩
  refine ⟨⟨a₀, ⟨fun _ ↦ Nat.zero_le _, fun N ↦ ⟨N + 1, Nat.le_succ N, Nat.succ_pos N⟩⟩⟩,
    ⟨a₁, ha₁⟩, fun h ↦ ?_⟩
  have h1 : a₀ 1 = a₁ 1 := congrFun (congrArg Subtype.val h) 1
  simp [a₀, a₁] at h1

/-- Sharpness of non-eventual-maximality for uniqueness of `cantorSeqEval`: there exist a valid
`IsCantorSeq` and a distinct sequence satisfying `∀ k, b k ≤ k` (but eventually equal to `k`) with
equal real evaluation. -/
theorem exists_ne_cantorSeqEval_eq_of_not_isCantorSeq :
    ∃ a b : ℕ → ℕ,
      IsCantorSeq a ∧ (∀ k : ℕ, b k ≤ k) ∧ ¬ IsCantorSeq b ∧ a ≠ b ∧
        cantorSeqEval a = cantorSeqEval b := by
  let a : ℕ → ℕ := fun k ↦ if k = 1 then 1 else 0
  let b : ℕ → ℕ := fun k ↦ if 2 ≤ k then k else 0
  have ha : IsCantorSeq a :=
    ⟨fun k ↦ by dsimp [a]; split_ifs with h; exacts [h ▸ le_rfl, Nat.zero_le k],
     fun N ↦ ⟨max N 2, le_max_left N 2, by dsimp [a]; simp [show max N 2 ≠ 1 by omega]⟩⟩
  have hb_le : ∀ k : ℕ, b k ≤ k := fun k ↦ by
    dsimp [b]; split_ifs; exacts [le_rfl, Nat.zero_le k]
  have hb_not : ¬ IsCantorSeq b := fun h ↦ by
    obtain ⟨k, hk2, hk_lt⟩ := h.2 2; dsimp [b] at hk_lt; simp [hk2] at hk_lt
  have hne : a ≠ b := fun h ↦ by have h2 : a 2 = b 2 := congrFun h 2; simp [a, b] at h2
  have hva : cantorSeqEval a = (1 / 2 : ℝ) := by
    have hsupp : ∀ k : ℕ, k ∉ ({1} : Finset ℕ) →
        (a k : ℝ) / ((k + 1).factorial : ℝ) = 0 := fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; dsimp [a]; simp [hk]
    rw [cantorSeqEval_eq_tsum, tsum_eq_sum hsupp, Finset.sum_singleton]
    dsimp [a]; norm_num [Nat.factorial]
  have hvb : cantorSeqEval b = (1 / 2 : ℝ) := by
    have hfun : (fun k : ℕ ↦ (b k : ℝ) / ((k + 1).factorial : ℝ)) =
        fun k : ℕ ↦ if (1 : ℕ) < k then (k : ℝ) / ((k + 1).factorial : ℝ) else 0 := by
      ext k; dsimp [b]
      by_cases hk : 2 ≤ k
      · simp [hk, show (1 : ℕ) < k by omega]
      · simp [hk, show ¬ (1 : ℕ) < k by omega]
    rw [cantorSeqEval_eq_tsum, hfun, cantorTail_nat_tsum_eq 1]; norm_num [Nat.factorial]
  exact ⟨a, b, ha, hb_le, hb_not, hne, hva.trans hvb.symm⟩

end PaperLib
end
