/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# One-Dimensional Coprime Dirichlet Approximation

This module proves one-dimensional coprime Dirichlet Diophantine approximation theorems with a
real denominator cutoff $K \ge 1$, unconditionally under standard Lean axioms in
`namespace PaperLib.NumberTheory.DiophantineApproximation`.

Given any real cutoff $K \ge 1$ and any real number $\alpha \in \mathbb{R}$, applying integer-cutoff
Dirichlet approximation at $n := \lfloor K \rfloor \ge 1$ and reducing the resulting fraction to
lowest terms produces $a \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $1 \le q \le K$,
$\gcd(|a|, q) = 1$, and $|\alpha - a / q| \le 1 / (q K) \le 1 / q^2$.

## Main results

- `PaperLib.NumberTheory.DiophantineApproximation.exists_coprime_rat_abs_sub_le`: coprime rational
  approximation with `Nat.Coprime a.natAbs q`, `1 ≤ q`, `(q : ℝ) ≤ K`, and
  `|α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K)`.
- `PaperLib.NumberTheory.DiophantineApproximation.exists_isCoprime_rat_abs_sub_le`: ring-coprime
  variant with `IsCoprime a (q : ℤ)`.
- `PaperLib.NumberTheory.DiophantineApproximation.exists_coprime_rat_abs_sub_sq_le`: quadratic
  bound `|α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2` with `1 ≤ q`, `(q : ℝ) ≤ K`, and
  `Nat.Coprime a.natAbs q`.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., revised by
  D. R. Heath-Brown and J. H. Silverman, Oxford University Press, 2008,
  `doi:10.1093/oso/9780199219858.001.0001`.
- J. W. S. Cassels, *An Introduction to Diophantine Approximation*, Cambridge Tracts in
  Mathematics and Mathematical Physics **45**, Cambridge University Press, Cambridge, 1957.
- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer-Verlag, Berlin, 1980, `doi:10.1007/bfb0087376`.

## Tags

Diophantine approximation, Dirichlet approximation, coprime rational approximation
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation

/-- **One-dimensional coprime Dirichlet approximation (real denominator cutoff):**
For every real `K ≥ 1` and `α : ℝ`, there exist `a : ℤ` and `q : ℕ` with `1 ≤ q`, `(q : ℝ) ≤ K`,
`Nat.Coprime a.natAbs q`, and `|α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K)`. -/
theorem exists_coprime_rat_abs_sub_le {K : ℝ} (hK : 1 ≤ K) (α : ℝ) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ K ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K) := by
  let n : ℕ := ⌊K⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr hK
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn_pos
  have hq1 : 1 ≤ r.den := r.den_pos
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr hq1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hq_le_n : (r.den : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hr_den
  have hq_le_K : (r.den : ℝ) ≤ K := hq_le_n.trans (Nat.floor_le hK_pos.le)
  have hK_lt : K < (n : ℝ) + 1 := Nat.lt_floor_add_one K
  refine ⟨r.num, r.den, hq1, hq_le_K, r.reduced, ?_⟩
  rw [← Rat.cast_def]
  refine hr_approx.trans ?_
  have hmul : (r.den : ℝ) * K ≤ ((n : ℝ) + 1) * (r.den : ℝ) := by
    rw [mul_comm ((n : ℝ) + 1) (r.den : ℝ)]
    exact mul_le_mul_of_nonneg_left hK_lt.le hq_pos.le
  exact one_div_le_one_div_of_le (mul_pos hq_pos hK_pos) hmul

/-- **One-dimensional coprime Dirichlet approximation (`IsCoprime` form):**
For every real `K ≥ 1` and `α : ℝ`, there exist `a : ℤ` and `q : ℕ` with `1 ≤ q`, `(q : ℝ) ≤ K`,
`IsCoprime a (q : ℤ)`, and `|α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K)`. -/
theorem exists_isCoprime_rat_abs_sub_le {K : ℝ} (hK : 1 ≤ K) (α : ℝ) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ K ∧ IsCoprime a (q : ℤ) ∧
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K) := by
  obtain ⟨a, q, hq1, hqK, hcop, happrox⟩ := exists_coprime_rat_abs_sub_le hK α
  have hiscop : IsCoprime a (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop
  exact ⟨a, q, hq1, hqK, hiscop, happrox⟩

/-- **One-dimensional coprime Dirichlet approximation (quadratic denominator bound):**
For every real `K ≥ 1` and `α : ℝ`, there exist `a : ℤ` and `q : ℕ` with `1 ≤ q`, `(q : ℝ) ≤ K`,
`Nat.Coprime a.natAbs q`, and `|α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2`. -/
theorem exists_coprime_rat_abs_sub_sq_le {K : ℝ} (hK : 1 ≤ K) (α : ℝ) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ K ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨a, q, hq1, hqK, hcop, happrox⟩ := exists_coprime_rat_abs_sub_le hK α
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hsq_le : (q : ℝ) ^ 2 ≤ (q : ℝ) * K := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hqK hq_pos.le
  have hdiv_le : 1 / ((q : ℝ) * K) ≤ 1 / (q : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) hsq_le
  exact ⟨a, q, hq1, hqK, hcop, happrox.trans hdiv_le⟩

example :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ (5 / 2 : ℝ) ∧ Nat.Coprime a.natAbs q ∧
      |(7 / 11 : ℝ) - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (5 / 2 : ℝ)) :=
  exists_coprime_rat_abs_sub_le (by norm_num) (7 / 11 : ℝ)

end PaperLib.NumberTheory.DiophantineApproximation
