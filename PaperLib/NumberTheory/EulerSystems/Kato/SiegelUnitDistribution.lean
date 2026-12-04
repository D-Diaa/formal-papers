/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second Bernoulli Distribution Law and Integrality of Smoothed Siegel-Unit Cusp Orders

This module develops the real-valued second Bernoulli polynomial $B_2(x) = x^2 - x + 1/6$, its
periodic avatar $\widetilde{B}_2(x) = B_2(\{x\})$ on $\mathbb{R}/\mathbb{Z}$, Raabe's
multiplication-distribution identity on both $B_2$ and $\widetilde{B}_2$, and the strict
$\mathbb{Z}$-integrality of the $c$-smoothed Siegel-unit cusp order
$$
  \mathrm{ord}_{L, c}(a)
    = L \cdot \frac{c^2 B_2(\{a / L\}) - B_2(\{c a / L\})}{2}
$$
whenever $L \ge 2$ and $\gcd(c, 6L) = 1$, following Kubert and Lang (*Modular Units*, Springer,
1981, Chapter 2, Section 2) and Kato (*Astérisque* 295, 2004, Proposition 1.3 and Section 1.5).

## Main declarations

* `bernoulliQuad`: the quadratic Bernoulli polynomial $B_2(x) = x^2 - x + 1/6$ on $\mathbb{R}$,
  together with boundary values `bernoulliQuad_zero`, `bernoulliQuad_one`, midpoint value
  `bernoulliQuad_half`, reflection symmetry `bernoulliQuad_one_sub`, rational specialization
  `bernoulliQuad_ratCast`, power-sum identities `two_mul_sum_range_id` and `six_mul_sum_range_sq`,
  and Raabe's identity `bernoulliQuad_raabe`.
* `periodicBernoulliQuad`: the periodic second Bernoulli function $\widetilde{B}_2(x) = B_2(\{x\})$
  with lattice periodicity `periodicBernoulliQuad_add_int`, evenness `periodicBernoulliQuad_neg`,
  and periodic Raabe distribution law `periodicBernoulliQuad_raabe`.
* `smoothedCuspOrder` and `smoothedCuspOrderInt`: the real-valued $c$-smoothed cusp order and its
  closed Euclidean-division integer formula, supported by `twentyFour_dvd_sq_sub_one`, congruence
  invariance `smoothedCuspOrder_add_mul`, parity `smoothedCuspOrder_neg`, exact integrality
  `smoothedCuspOrder_eq_intCast`, ground evaluations `smoothedCuspOrderInt_evals` and
  `smoothedCuspOrder_ground_evals`, sharpness witnesses `smoothedCuspOrder_nonintegral`, and the
  combined theorem `bernoulliTwo_distribution_and_cuspOrder`.
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution

/-! ### Finite Power Sums and the Quadratic Bernoulli Polynomial -/

/-- The quadratic Bernoulli polynomial $B_2(x) = x^2 - x + 1/6$ evaluated on $\mathbb{R}$. -/
@[expose] noncomputable def bernoulliQuad (x : ℝ) : ℝ :=
  x ^ 2 - x + (1 : ℝ) / 6

/-- The periodic second Bernoulli function $\widetilde{B}_2(x) = B_2(\{x\})$ on $\mathbb{R}$. -/
@[expose] noncomputable def periodicBernoulliQuad (x : ℝ) : ℝ :=
  bernoulliQuad (Int.fract x)

/-- Twice the sum of the first $m$ natural numbers in $\mathbb{R}$ equals $m(m - 1)$. -/
theorem two_mul_sum_range_id (m : ℕ) :
    2 * ∑ r ∈ Finset.range m, (r : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Six times the sum of the first $m$ squares in $\mathbb{R}$ equals $m(m - 1)(2m - 1)$. -/
theorem six_mul_sum_range_sq (m : ℕ) :
    6 * ∑ r ∈ Finset.range m, (r : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Evaluation of $B_2$ at $0$ gives the second Bernoulli number $1/6$. -/
@[scoped simp]
theorem bernoulliQuad_zero : bernoulliQuad 0 = (1 : ℝ) / 6 := by
  unfold bernoulliQuad
  ring

/-- Evaluation of $B_2$ at $1$ gives $1/6$. -/
@[scoped simp]
theorem bernoulliQuad_one : bernoulliQuad 1 = (1 : ℝ) / 6 := by
  unfold bernoulliQuad
  ring

/-- Evaluation of $B_2$ at the midpoint $1/2$ gives $-1/12$. -/
theorem bernoulliQuad_half : bernoulliQuad ((1 : ℝ) / 2) = -(1 : ℝ) / 12 := by
  unfold bernoulliQuad
  ring

/-- Reflection symmetry $B_2(1 - x) = B_2(x)$ of the second Bernoulli polynomial. -/
theorem bernoulliQuad_one_sub (x : ℝ) :
    bernoulliQuad (1 - x) = bernoulliQuad x := by
  unfold bernoulliQuad
  ring

/-- Compatibility of `bernoulliQuad` on rational inputs with `Polynomial.bernoulli 2`. -/
theorem bernoulliQuad_ratCast (q : ℚ) :
    bernoulliQuad (q : ℝ) = (((Polynomial.bernoulli 2).eval q : ℚ) : ℝ) := by
  have hpoly : (Polynomial.bernoulli 2).eval q = q ^ 2 - q + 1 / 6 := by
    rw [Polynomial.bernoulli_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.eval_add, Polynomial.eval_monomial]
    have h2 : (2 : ℕ) ≠ 1 := by omega
    have h0 : (0 : ℕ) ≠ 1 := by omega
    rw [bernoulli_eq_bernoulli'_of_ne_one h2, bernoulli'_two, bernoulli_one,
      bernoulli_eq_bernoulli'_of_ne_one h0, bernoulli'_zero]
    norm_num [Nat.choose]
    ring
  rw [hpoly]
  unfold bernoulliQuad
  push_cast
  ring

/-- Raabe's multiplication-distribution identity for the quadratic Bernoulli polynomial $B_2$. -/
theorem bernoulliQuad_raabe {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑ r ∈ Finset.range m, bernoulliQuad ((x + (r : ℝ)) / (m : ℝ)) =
      bernoulliQuad x / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  have hsum :
      ∑ r ∈ Finset.range m, bernoulliQuad ((x + (r : ℝ)) / (m : ℝ)) =
        (m : ℝ) * (x / (m : ℝ)) ^ 2 +
          (2 * x / (m : ℝ) ^ 2 - 1 / (m : ℝ)) * (∑ r ∈ Finset.range m, (r : ℝ)) +
          (1 / (m : ℝ) ^ 2) * (∑ r ∈ Finset.range m, (r : ℝ) ^ 2) +
          (m : ℝ) * (-(x / (m : ℝ)) + (1 : ℝ) / 6) := by
    have hterm : ∀ r : ℕ,
        bernoulliQuad ((x + (r : ℝ)) / (m : ℝ)) =
          (x / (m : ℝ)) ^ 2 +
            ((2 * x / (m : ℝ) ^ 2 - 1 / (m : ℝ)) * (r : ℝ) +
              ((1 / (m : ℝ) ^ 2) * (r : ℝ) ^ 2 +
                (-(x / (m : ℝ)) + (1 : ℝ) / 6))) := by
      intro r
      unfold bernoulliQuad
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h1 : ∑ r ∈ Finset.range m, (r : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    linarith [two_mul_sum_range_id m]
  have h2 :
      ∑ r ∈ Finset.range m, (r : ℝ) ^ 2 =
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    linarith [six_mul_sum_range_sq m]
  rw [hsum, h1, h2]
  unfold bernoulliQuad
  field_simp [hm_ne]
  ring

/-! ### Periodic Second Bernoulli Function and Distribution on $\mathbb{R}/\mathbb{Z}$ -/

/-- Evaluation of the periodic second Bernoulli function at $0$ gives $1/6$. -/
@[scoped simp]
theorem periodicBernoulliQuad_zero : periodicBernoulliQuad 0 = (1 : ℝ) / 6 := by
  unfold periodicBernoulliQuad
  rw [Int.fract_zero, bernoulliQuad_zero]

/-- Evaluation of the periodic second Bernoulli function at any integer gives $1/6$. -/
@[scoped simp]
theorem periodicBernoulliQuad_intCast (n : ℤ) :
    periodicBernoulliQuad (n : ℝ) = (1 : ℝ) / 6 := by
  unfold periodicBernoulliQuad
  rw [Int.fract_intCast, bernoulliQuad_zero]

/-- Invariance of $\widetilde{B}_2(x) = B_2(\{x\})$ under integer translations. -/
theorem periodicBernoulliQuad_add_int (x : ℝ) (n : ℤ) :
    periodicBernoulliQuad (x + (n : ℝ)) = periodicBernoulliQuad x := by
  unfold periodicBernoulliQuad
  rw [Int.fract_add_intCast]

/-- Evenness $\widetilde{B}_2(-x) = \widetilde{B}_2(x)$ of the periodic Bernoulli function. -/
theorem periodicBernoulliQuad_neg (x : ℝ) :
    periodicBernoulliQuad (-x) = periodicBernoulliQuad x := by
  unfold periodicBernoulliQuad
  by_cases hx : Int.fract x = 0
  · have hfloor : x = (⌊x⌋ : ℝ) := by
      have hf : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
      linarith
    have hneg : Int.fract (-x) = 0 := by
      rw [hfloor]
      exact_mod_cast Int.fract_intCast (-⌊x⌋)
    rw [hx, hneg]
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have hlt1 : Int.fract x < 1 := Int.fract_lt_one x
    have hneg_fract : Int.fract (-x) = 1 - Int.fract x := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⟨-⌊x⌋ - 1, ?_⟩⟩
      have hf : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
      push_cast
      linarith
    rw [hneg_fract]
    exact bernoulliQuad_one_sub (Int.fract x)

private theorem periodicBernoulliQuad_sum_add_one {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑ r ∈ Finset.range m, periodicBernoulliQuad ((x + 1 + (r : ℝ)) / (m : ℝ)) =
      ∑ r ∈ Finset.range m, periodicBernoulliQuad ((x + (r : ℝ)) / (m : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hm_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : k + 1 ≠ 0)
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid :
      ∑ r ∈ Finset.range k,
          periodicBernoulliQuad ((x + 1 + (r : ℝ)) / ((k + 1 : ℕ) : ℝ)) =
        ∑ r ∈ Finset.range k,
          periodicBernoulliQuad ((x + ((r + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    push_cast
    ring
  have hend :
      periodicBernoulliQuad ((x + 1 + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) =
        periodicBernoulliQuad ((x + ((0 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
    have hshift :
        (x + 1 + (k : ℝ)) / ((k + 1 : ℕ) : ℝ) =
          (x + ((0 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) + ((1 : ℤ) : ℝ) := by
      push_cast
      field_simp [hm_ne]
      ring
    rw [hshift, periodicBernoulliQuad_add_int]
  rw [hmid, hend]

private theorem periodicBernoulliQuad_sum_add_int {m : ℕ} (hm : 1 ≤ m) (x : ℝ) (z : ℤ) :
    ∑ r ∈ Finset.range m, periodicBernoulliQuad ((x + (z : ℝ) + (r : ℝ)) / (m : ℝ)) =
      ∑ r ∈ Finset.range m, periodicBernoulliQuad ((x + (r : ℝ)) / (m : ℝ)) := by
  cases z with
  | ofNat n =>
    induction n with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, add_zero]
    | succ k ih =>
      have hstep :
          (x + ((Int.ofNat (k + 1) : ℤ) : ℝ)) = (x + ((Int.ofNat k : ℤ) : ℝ)) + 1 := by
        simp only [Int.ofNat_eq_natCast]
        push_cast
        ring
      simp_rw [hstep]
      rw [periodicBernoulliQuad_sum_add_one hm, ih]
  | negSucc n =>
    induction n with
    | zero =>
      have hstep : x + ((Int.negSucc 0 : ℤ) : ℝ) + 1 = x := by
        push_cast
        ring
      have h1 := periodicBernoulliQuad_sum_add_one hm (x + ((Int.negSucc 0 : ℤ) : ℝ))
      rw [hstep] at h1
      exact h1.symm
    | succ k ih =>
      have hstep :
          x + ((Int.negSucc (k + 1) : ℤ) : ℝ) + 1 = x + ((Int.negSucc k : ℤ) : ℝ) := by
        push_cast
        ring
      have h1 := periodicBernoulliQuad_sum_add_one hm (x + ((Int.negSucc (k + 1) : ℤ) : ℝ))
      rw [hstep] at h1
      exact h1.symm.trans ih

/-- Raabe distribution law for the periodic second Bernoulli function
$\widetilde{B}_2$ on $\mathbb{R}$. -/
theorem periodicBernoulliQuad_raabe {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∑ r ∈ Finset.range m, periodicBernoulliQuad ((x + (r : ℝ)) / (m : ℝ)) =
      periodicBernoulliQuad x / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 0 < m)
  have hx_decomp : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx_decomp]
  rw [periodicBernoulliQuad_sum_add_int hm (Int.fract x) ⌊x⌋]
  have hunit :
      ∑ r ∈ Finset.range m, periodicBernoulliQuad ((Int.fract x + (r : ℝ)) / (m : ℝ)) =
        ∑ r ∈ Finset.range m, bernoulliQuad ((Int.fract x + (r : ℝ)) / (m : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    unfold periodicBernoulliQuad
    congr 1
    rw [Int.fract_eq_iff]
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by
      have hr_nat : r + 1 ≤ m := by omega
      have hr_cast : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr_nat
      linarith
    have hnonneg : 0 ≤ (Int.fract x + (r : ℝ)) / (m : ℝ) := by
      refine div_nonneg ?_ (le_of_lt hm_pos)
      linarith [Int.fract_nonneg x, Nat.cast_nonneg (α := ℝ) r]
    have hlt : (Int.fract x + (r : ℝ)) / (m : ℝ) < 1 := by
      rw [div_lt_one hm_pos]
      linarith [Int.fract_lt_one x]
    refine ⟨hnonneg, hlt, ⟨0, ?_⟩⟩
    rw [Int.cast_zero, sub_self]
  rw [hunit, bernoulliQuad_raabe hm (Int.fract x)]
  rfl

/-! ### Smoothed Siegel-Unit Cusp Orders and Strict $\mathbb{Z}$-Integrality -/

/-- The real-valued $c$-smoothed Siegel-unit cusp order at level $L$ and
residue $a \in \mathbb{Z}$, defined by
$L \cdot (c^2 \widetilde{B}_2(a / L) - \widetilde{B}_2(ca / L)) / 2$. -/
@[expose] noncomputable def smoothedCuspOrder (L c : ℕ) (a : ℤ) : ℝ :=
  (L : ℝ) * (((c : ℝ) ^ 2 * periodicBernoulliQuad ((a : ℝ) / (L : ℝ)) -
    periodicBernoulliQuad (((c : ℤ) * a : ℤ) / (L : ℝ))) / 2)

/-- Explicit integer cusp-order formula via Euclidean division $c (a \bmod L) = L q + s$:
$\frac{c^2 - 1}{12} L + c r q - \frac{q(q + 1)}{2} L - \frac{c(c - 1)}{2} r$. -/
@[expose] def smoothedCuspOrderInt (L c : ℕ) (a : ℤ) : ℤ :=
  (((c : ℤ) ^ 2 - 1) / 12) * (L : ℤ) +
    (c : ℤ) * (a % (L : ℤ)) * (((c : ℤ) * (a % (L : ℤ))) / (L : ℤ)) -
    ((((c : ℤ) * (a % (L : ℤ))) / (L : ℤ)) *
      ((((c : ℤ) * (a % (L : ℤ))) / (L : ℤ)) + 1) / 2) * (L : ℤ) -
    (((c : ℤ) * ((c : ℤ) - 1)) / 2) * (a % (L : ℤ))

/-- For every natural number $c$ coprime to $6$, $24$ divides $c^2 - 1$ in $\mathbb{Z}$. -/
theorem twentyFour_dvd_sq_sub_one {c : ℕ} (hc : Nat.Coprime c 6) :
    (24 : ℤ) ∣ (c : ℤ) ^ 2 - 1 := by
  have hnot2 : ¬ 2 ∣ c := by
    intro h2
    have hd : 2 ∣ Nat.gcd c 6 := Nat.dvd_gcd h2 (by omega)
    omega
  have hnot3 : ¬ 3 ∣ c := by
    intro h3
    have hd : 3 ∣ Nat.gcd c 6 := Nat.dvd_gcd h3 (by omega)
    omega
  have hmod : (c : ℤ) % 6 = 1 ∨ (c : ℤ) % 6 = 5 := by omega
  set q : ℤ := (c : ℤ) / 6
  have hdiv : 6 * q + (c : ℤ) % 6 = (c : ℤ) := Int.mul_ediv_add_emod (c : ℤ) 6
  have hq_par : q % 2 = 0 ∨ q % 2 = 1 := by omega
  set m : ℤ := q / 2
  have hq_div : 2 * m + q % 2 = q := Int.mul_ediv_add_emod q 2
  rcases hmod with hc1 | hc5
  · rcases hq_par with hq0 | hq1
    · refine ⟨m * (6 * m + 1), ?_⟩
      have hc_eq : (c : ℤ) = 12 * m + 1 := by linarith
      rw [hc_eq]
      ring
    · refine ⟨(2 * m + 1) * (3 * m + 2), ?_⟩
      have hc_eq : (c : ℤ) = 12 * m + 7 := by linarith
      rw [hc_eq]
      ring
  · rcases hq_par with hq0 | hq1
    · refine ⟨(2 * m + 1) * (3 * m + 1), ?_⟩
      have hc_eq : (c : ℤ) = 12 * m + 5 := by linarith
      rw [hc_eq]
      ring
    · refine ⟨(m + 1) * (6 * m + 5), ?_⟩
      have hc_eq : (c : ℤ) = 12 * m + 11 := by linarith
      rw [hc_eq]
      ring

/-- Congruence invariance $\mathrm{ord}_{L, c}(a + k L) = \mathrm{ord}_{L, c}(a)$ modulo $L$. -/
theorem smoothedCuspOrder_add_mul (L c : ℕ) (a k : ℤ) :
    smoothedCuspOrder L c (a + k * (L : ℤ)) = smoothedCuspOrder L c a := by
  by_cases hL : L = 0
  · subst hL
    simp only [smoothedCuspOrder, Nat.cast_zero, zero_mul]
  · have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL
    unfold smoothedCuspOrder
    have h1 : ((a + k * (L : ℤ) : ℤ) : ℝ) / (L : ℝ) = (a : ℝ) / (L : ℝ) + (k : ℝ) := by
      push_cast
      field_simp [hL_ne]
    have h2 :
        (((c : ℤ) * (a + k * (L : ℤ)) : ℤ) : ℝ) / (L : ℝ) =
          (((c : ℤ) * a : ℤ) : ℝ) / (L : ℝ) + (((c : ℤ) * k : ℤ) : ℝ) := by
      push_cast
      field_simp [hL_ne]
    rw [h1, h2, periodicBernoulliQuad_add_int, periodicBernoulliQuad_add_int]

/-- Sign symmetry $\mathrm{ord}_{L, c}(-a) = \mathrm{ord}_{L, c}(a)$ of the smoothed cusp order. -/
theorem smoothedCuspOrder_neg (L c : ℕ) (a : ℤ) :
    smoothedCuspOrder L c (-a) = smoothedCuspOrder L c a := by
  unfold smoothedCuspOrder
  have h1 : ((-a : ℤ) : ℝ) / (L : ℝ) = -((a : ℝ) / (L : ℝ)) := by
    push_cast
    ring
  have h2 : (((c : ℤ) * (-a) : ℤ) : ℝ) / (L : ℝ) = -((((c : ℤ) * a : ℤ) : ℝ) / (L : ℝ)) := by
    push_cast
    ring
  rw [h1, h2, periodicBernoulliQuad_neg, periodicBernoulliQuad_neg]

private theorem fract_int_div_nat {L : ℕ} (hL : 1 ≤ L) (b : ℤ) :
    Int.fract ((b : ℝ) / (L : ℝ)) = ((b % (L : ℤ) : ℤ) : ℝ) / (L : ℝ) := by
  have hL_int : (0 : ℤ) < (L : ℤ) := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hr_nonneg : (0 : ℤ) ≤ b % (L : ℤ) := Int.emod_nonneg b (ne_of_gt hL_int)
  have hr_lt : b % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos b hL_int
  rw [Int.fract_eq_iff]
  refine ⟨?_, ?_, ⟨b / (L : ℤ), ?_⟩⟩
  · exact div_nonneg (by exact_mod_cast hr_nonneg) (le_of_lt hL_pos)
  · rw [div_lt_one hL_pos]
    exact_mod_cast hr_lt
  · have hdiv : (L : ℤ) * (b / (L : ℤ)) + b % (L : ℤ) = b :=
      Int.mul_ediv_add_emod b (L : ℤ)
    have hdiv_r :
        (L : ℝ) * ((b / (L : ℤ) : ℤ) : ℝ) + ((b % (L : ℤ) : ℤ) : ℝ) = (b : ℝ) := by
      exact_mod_cast hdiv
    field_simp [hL_ne]
    linarith

private theorem two_mul_ediv_consec (z : ℤ) :
    2 * ((z * (z + 1)) / 2) = z * (z + 1) := by
  have hpar : z % 2 = 0 ∨ z % 2 = 1 := by omega
  set m : ℤ := z / 2
  have hz_div : 2 * m + z % 2 = z := Int.mul_ediv_add_emod z 2
  have hdvd : (2 : ℤ) ∣ z * (z + 1) := by
    rcases hpar with h0 | h1
    · refine ⟨m * (2 * m + 1), ?_⟩
      have hz_eq : z = 2 * m := by linarith
      rw [hz_eq]
      ring
    · refine ⟨(2 * m + 1) * (m + 1), ?_⟩
      have hz_eq : z = 2 * m + 1 := by linarith
      rw [hz_eq]
      ring
  exact Int.mul_ediv_cancel' hdvd

/-- Exact $\mathbb{Z}$-integrality and closed evaluation of `smoothedCuspOrder` for $L \ge 1$ and
$\gcd(c, 6) = 1$. -/
theorem smoothedCuspOrder_eq_intCast {L c : ℕ} (a : ℤ) (hL : 1 ≤ L)
    (hc : Nat.Coprime c 6) :
    smoothedCuspOrder L c a = (smoothedCuspOrderInt L c a : ℝ) := by
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  set r : ℤ := a % (L : ℤ)
  set q : ℤ := ((c : ℤ) * r) / (L : ℤ)
  set s : ℤ := ((c : ℤ) * r) % (L : ℤ)
  have hca_mod : ((c : ℤ) * a) % (L : ℤ) = s := by
    change ((c : ℤ) * a) % (L : ℤ) = ((c : ℤ) * (a % (L : ℤ))) % (L : ℤ)
    rw [Int.mul_emod (c : ℤ) a, Int.mul_emod (c : ℤ) (a % (L : ℤ)), Int.emod_emod]
  have hf1 : Int.fract ((a : ℝ) / (L : ℝ)) = (r : ℝ) / (L : ℝ) :=
    fract_int_div_nat hL a
  have hf2 : Int.fract (((c : ℤ) * a : ℤ) / (L : ℝ)) = (s : ℝ) / (L : ℝ) := by
    rw [fract_int_div_nat hL ((c : ℤ) * a), hca_mod]
  have hs_eq : (s : ℝ) = (c : ℝ) * (r : ℝ) - (q : ℝ) * (L : ℝ) := by
    have hdiv : (L : ℤ) * q + s = (c : ℤ) * r :=
      Int.mul_ediv_add_emod ((c : ℤ) * r) (L : ℤ)
    have hdiv_r : (L : ℝ) * (q : ℝ) + (s : ℝ) = (c : ℝ) * (r : ℝ) := by
      exact_mod_cast hdiv
    linarith
  have hdvd12 : (12 : ℤ) ∣ (c : ℤ) ^ 2 - 1 :=
    dvd_trans (by norm_num : (12 : ℤ) ∣ 24) (twentyFour_dvd_sq_sub_one hc)
  have hc12_int : 12 * (((c : ℤ) ^ 2 - 1) / 12) = (c : ℤ) ^ 2 - 1 :=
    Int.mul_ediv_cancel' hdvd12
  have hc12_div : ((((c : ℤ) ^ 2 - 1) / 12 : ℤ) : ℝ) = ((c : ℝ) ^ 2 - 1) / 12 := by
    have hcast : (12 : ℝ) * ((((c : ℤ) ^ 2 - 1) / 12 : ℤ) : ℝ) = (c : ℝ) ^ 2 - 1 := by
      exact_mod_cast hc12_int
    linarith
  have hq2_div : (((q * (q + 1)) / 2 : ℤ) : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
    have hcast : (2 : ℝ) * (((q * (q + 1)) / 2 : ℤ) : ℝ) = (q : ℝ) * ((q : ℝ) + 1) := by
      exact_mod_cast two_mul_ediv_consec q
    linarith
  have hc2_int : 2 * (((c : ℤ) * ((c : ℤ) - 1)) / 2) = (c : ℤ) * ((c : ℤ) - 1) := by
    have hshift : ((c : ℤ) - 1) * (((c : ℤ) - 1) + 1) = (c : ℤ) * ((c : ℤ) - 1) := by ring
    have hcon := two_mul_ediv_consec ((c : ℤ) - 1)
    rwa [hshift] at hcon
  have hc2_div :
      ((((c : ℤ) * ((c : ℤ) - 1)) / 2 : ℤ) : ℝ) = (c : ℝ) * ((c : ℝ) - 1) / 2 := by
    have hcast :
        (2 : ℝ) * ((((c : ℤ) * ((c : ℤ) - 1)) / 2 : ℤ) : ℝ) =
          (c : ℝ) * ((c : ℝ) - 1) := by
      exact_mod_cast hc2_int
    linarith
  unfold smoothedCuspOrder periodicBernoulliQuad bernoulliQuad smoothedCuspOrderInt
  rw [hf1, hf2, hs_eq]
  change (L : ℝ) *
      (((c : ℝ) ^ 2 * (((r : ℝ) / (L : ℝ)) ^ 2 - (r : ℝ) / (L : ℝ) + (1 : ℝ) / 6) -
        ((((c : ℝ) * (r : ℝ) - (q : ℝ) * (L : ℝ)) / (L : ℝ)) ^ 2 -
          ((c : ℝ) * (r : ℝ) - (q : ℝ) * (L : ℝ)) / (L : ℝ) + (1 : ℝ) / 6)) / 2) =
    ((((((c : ℤ) ^ 2 - 1) / 12) * (L : ℤ) + (c : ℤ) * r * q -
      ((q * (q + 1)) / 2) * (L : ℤ) -
      (((c : ℤ) * ((c : ℤ) - 1)) / 2) * r : ℤ)) : ℝ)
  push_cast
  rw [hc12_div, hq2_div, hc2_div]
  field_simp [hL_ne]
  ring

/-- Raabe multiplication-distribution identity for $B_2(x) = x^2 - x + 1/6$ together with strict
$\mathbb{Z}$-integrality of the $c$-smoothed Siegel-unit cusp order for $L \ge 2$ and
$\gcd(c, 6L) = 1$. -/
theorem bernoulliTwo_distribution_and_cuspOrder :
    let B2 : ℝ → ℝ := fun x ↦ x ^ 2 - x + (1 : ℝ) / 6
    (∀ (m : ℕ), 1 ≤ m → ∀ x : ℝ,
      ∑ r ∈ Finset.range m, B2 ((x + (r : ℝ)) / (m : ℝ)) = B2 x / (m : ℝ)) ∧
    (∀ (L c : ℕ) (a : ℤ), 2 ≤ L → Nat.Coprime c (6 * L) →
      ∃ n_ord : ℤ,
        (L : ℝ) * (((c : ℝ) ^ 2 * B2 (Int.fract ((a : ℝ) / (L : ℝ))) -
          B2 (Int.fract (((c : ℤ) * a : ℤ) / (L : ℝ)))) / 2) = (n_ord : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro m hm x
    exact bernoulliQuad_raabe hm x
  · intro L c a hL hc
    have hL1 : 1 ≤ L := by omega
    have hc6 : Nat.Coprime c 6 := hc.coprime_mul_right_right
    exact ⟨smoothedCuspOrderInt L c a, smoothedCuspOrder_eq_intCast a hL1 hc6⟩

/-! ### Explicit Ground Evaluations and Sharpness of the Coprimality Hypothesis -/

/-- Closed integer evaluations of `smoothedCuspOrderInt` at $(L, c, a) \in
\{(2, 5, 1), (3, 5, 1), (4, 5, 1), (5, 7, 1)\}$. -/
theorem smoothedCuspOrderInt_evals :
    smoothedCuspOrderInt 2 5 1 = -2 ∧
      smoothedCuspOrderInt 3 5 1 = -2 ∧
      smoothedCuspOrderInt 4 5 1 = -1 ∧
      smoothedCuspOrderInt 5 7 1 = 1 := by
  unfold smoothedCuspOrderInt
  norm_num

/-- Closed real evaluations of `smoothedCuspOrder` at $(L, c, a) \in
\{(2, 5, 1), (3, 5, 1), (4, 5, 1), (5, 7, 1)\}$. -/
theorem smoothedCuspOrder_ground_evals :
    smoothedCuspOrder 2 5 1 = (-2 : ℝ) ∧
      smoothedCuspOrder 3 5 1 = (-2 : ℝ) ∧
      smoothedCuspOrder 4 5 1 = (-1 : ℝ) ∧
      smoothedCuspOrder 5 7 1 = (1 : ℝ) := by
  have hc5 : Nat.Coprime 5 6 := by norm_num
  have hc7 : Nat.Coprime 7 6 := by norm_num
  rcases smoothedCuspOrderInt_evals with ⟨h25, h35, h45, h57⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smoothedCuspOrder_eq_intCast 1 (by omega) hc5, h25]
    norm_num
  · rw [smoothedCuspOrder_eq_intCast 1 (by omega) hc5, h35]
    norm_num
  · rw [smoothedCuspOrder_eq_intCast 1 (by omega) hc5, h45]
    norm_num
  · rw [smoothedCuspOrder_eq_intCast 1 (by omega) hc7, h57]
    norm_num

/-- Sharpness of $\gcd(c, 6) = 1$: at $(L, c, a) = (3, 2, 1)$ (where $2 \mid c$ while
$\gcd(c, L) = 1$) and $(L, c, a) = (2, 3, 1)$ (where $3 \mid c$ while $\gcd(c, L) = 1$),
`smoothedCuspOrder` takes the non-integral values $-1/4$ and $-2/3$. -/
theorem smoothedCuspOrder_nonintegral :
    smoothedCuspOrder 3 2 1 = -(1 : ℝ) / 4 ∧
      (∀ n : ℤ, smoothedCuspOrder 3 2 1 ≠ (n : ℝ)) ∧
      smoothedCuspOrder 2 3 1 = -(2 : ℝ) / 3 ∧
      (∀ n : ℤ, smoothedCuspOrder 2 3 1 ≠ (n : ℝ)) := by
  have heval32 : smoothedCuspOrder 3 2 1 = -(1 : ℝ) / 4 := by
    unfold smoothedCuspOrder periodicBernoulliQuad bernoulliQuad
    have hf1 : Int.fract (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 / 3 := by
      simpa using fract_int_div_nat (L := 3) (by omega) 1
    have hf2 : Int.fract ((((2 : ℕ) : ℤ) * 1 : ℤ) / ((3 : ℕ) : ℝ)) = 2 / 3 := by
      simpa using fract_int_div_nat (L := 3) (by omega) 2
    rw [hf1, hf2]
    norm_num
  have heval23 : smoothedCuspOrder 2 3 1 = -(2 : ℝ) / 3 := by
    unfold smoothedCuspOrder periodicBernoulliQuad bernoulliQuad
    have hf1 : Int.fract (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by
      simpa using fract_int_div_nat (L := 2) (by omega) 1
    have hf2 : Int.fract ((((3 : ℕ) : ℤ) * 1 : ℤ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by
      simpa using fract_int_div_nat (L := 2) (by omega) 3
    rw [hf1, hf2]
    norm_num
  refine ⟨heval32, ?_, heval23, ?_⟩
  · intro n hn
    rw [heval32] at hn
    have hmul : (4 * n : ℤ) = (-1 : ℤ) := by
      have hr : ((4 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hr
    omega
  · intro n hn
    rw [heval23] at hn
    have hmul : (3 * n : ℤ) = (-2 : ℤ) := by
      have hr : ((3 * n : ℤ) : ℝ) = ((-2 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hr
    omega

end PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution

end
