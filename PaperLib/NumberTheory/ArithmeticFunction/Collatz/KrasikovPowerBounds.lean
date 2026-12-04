/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.Collatz.KrasikovCertificate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real Power-Law Bounds from the Modulo-$3^9$ Krasikov Certificate

This module lifts the exact integer linear-programming dual inequality
`PaperLib.NumberTheory.Collatz.krasikovWeight_dual_le` to real-exponent inequalities at
$\gamma = 81 / 100$ over integers $m \in \mathbb{Z}$ with $|m| \ge 500$ and $3 \nmid m$ under
standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.Collatz.rat_le_two_rpow_neg_eighty_one_hundredths`,
  `PaperLib.NumberTheory.Collatz.rat_le_ratio_rpow_eighty_one_hundredths`: certified rational lower
  bounds $5703 / 10000 \le 2^{-81/100}$ and $13876 / 10000 \le (1500 / 1001)^{81/100}$.
* `PaperLib.NumberTheory.Collatz.odd_collatz_preimage_props`,
  `PaperLib.NumberTheory.Collatz.odd_collatz_preimage_abs_le`: parity, exact Collatz inversion,
  non-divisibility by $3$, and height bound $1500 \, |b| \le 1001 \, |m|$ for odd Collatz preimages
  $b = (2m - 1) / 3$ at branching residues $(m \bmod 3^9) \bmod 9 \in \{2, 8\}$.
* `PaperLib.NumberTheory.Collatz.krasikovWeight_base_rpow_le`,
  `PaperLib.NumberTheory.Collatz.krasikovWeight_even_rpow_le`,
  `PaperLib.NumberTheory.Collatz.krasikovWeight_branch_rpow_le`: uniform base bound and real
  $81 / 100$ weighted inverse height-power inequalities on $\mathbb{Z}$.

## References

* D. Applegate and J. C. Lagarias, *Density bounds for the $3x + 1$ problem. II. Krasikov
  inequalities*, Mathematics of Computation **64** (1995), no. 210, 949–968, doi:10.2307/2153346.
* I. Krasikov and J. C. Lagarias, *Bounds for the $3x + 1$ problem using difference inequalities*,
  Acta Arithmetica **109** (2003), no. 3, 237–258, doi:10.4064/aa109-3-4.

## Tags

Collatz problem, Krasikov inequalities, power-law bounds, backward preimages
-/

public section

namespace PaperLib.NumberTheory.Collatz

/-- Certified rational lower bound $5703 / 10000 \le 2^{-81/100}$. -/
theorem rat_le_two_rpow_neg_eighty_one_hundredths :
    (5703 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(81 / 100 : ℝ)) := by
  have hpow : ((2 : ℝ) ^ (-(81 / 100 : ℝ))) ^ (100 : ℕ) = ((2 : ℝ) ^ (81 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(81 / 100 : ℝ) * (100 : ℕ) = -((81 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hnum : (5703 / 10000 : ℝ) ^ (100 : ℕ) ≤ ((2 : ℝ) ^ (81 : ℕ))⁻¹ := by norm_num
  rw [← hpow] at hnum
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hnum

/-- Certified rational lower bound $13876 / 10000 \le (1500 / 1001)^{81/100}$. -/
theorem rat_le_ratio_rpow_eighty_one_hundredths :
    (13876 / 10000 : ℝ) ≤ (1500 / 1001 : ℝ) ^ (81 / 100 : ℝ) := by
  have hpow :
      ((1500 / 1001 : ℝ) ^ (81 / 100 : ℝ)) ^ (100 : ℕ) = (1500 / 1001 : ℝ) ^ (81 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1500 / 1001)]
    have hexp : (81 / 100 : ℝ) * (100 : ℕ) = ((81 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hnum : (13876 / 10000 : ℝ) ^ (100 : ℕ) ≤ (1500 / 1001 : ℝ) ^ (81 : ℕ) := by norm_num
  rw [← hpow] at hnum
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hnum

/-- For any integer `m` whose modulo-$3^9$ representative lies in $\{2, 8\} \pmod{9}$, the odd
preimage $b = (2m - 1) / 3$ is odd, satisfies $3b + 1 = 2m$, and is not divisible by $3$. -/
theorem odd_collatz_preimage_props {m : ℤ}
    (hbr : (m % 19683).toNat % 9 = 2 ∨ (m % 19683).toNat % 9 = 8) :
    ((2 * m - 1) / 3) % 2 ≠ 0 ∧ 3 * ((2 * m - 1) / 3) + 1 = 2 * m ∧
      ((2 * m - 1) / 3) % 3 ≠ 0 := by
  omega

/-- For $|m| \ge 500$ with $(m \bmod 19683) \bmod 9 \in \{2, 8\}$, the odd preimage
$b = (2m - 1) / 3$ is nonzero and satisfies $1500 \, |b| \le 1001 \, |m|$ in $\mathbb{R}$. -/
theorem odd_collatz_preimage_abs_le {m : ℤ} (hm500 : 500 ≤ |m|)
    (hbr : (m % 19683).toNat % 9 = 2 ∨ (m % 19683).toNat % 9 = 8) :
    0 < |(((2 * m - 1) / 3 : ℤ) : ℝ)| ∧
      1500 * |(((2 * m - 1) / 3 : ℤ) : ℝ)| ≤ 1001 * |(m : ℝ)| := by
  have hprops := odd_collatz_preimage_props hbr
  have hb_int : 0 < |(2 * m - 1) / 3| ∧ 1500 * |(2 * m - 1) / 3| ≤ 1001 * |m| := by
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [abs_of_nonneg hm0] at hm500 ⊢
      rw [abs_of_nonneg (by omega : 0 ≤ (2 * m - 1) / 3)]
      omega
    · rw [abs_of_neg hm0] at hm500 ⊢
      rw [abs_of_neg (by omega : (2 * m - 1) / 3 < 0)]
      omega
  have hb_pos : (0 : ℝ) < ((|(2 * m - 1) / 3| : ℤ) : ℝ) := by exact_mod_cast hb_int.1
  have hb_le :
      (1500 : ℝ) * ((|(2 * m - 1) / 3| : ℤ) : ℝ) ≤ 1001 * ((|m| : ℤ) : ℝ) := by
    exact_mod_cast hb_int.2
  rw [Int.cast_abs] at hb_pos hb_le
  rw [Int.cast_abs] at hb_le
  exact ⟨hb_pos, hb_le⟩

private theorem toNat_two_mul_mod (m : ℤ) :
    ((2 * m) % 19683).toNat = (2 * (m % 19683).toNat) % 19683 := by
  omega

private theorem min_le_odd_preimage_weight {m : ℤ}
    (hbr : (m % 19683).toNat % 9 = 2 ∨ (m % 19683).toNat % 9 = 8) :
    min (krasikovWeight (((2 * (m % 19683).toNat - 1) / 3) % 6561))
      (min (krasikovWeight (((2 * (m % 19683).toNat - 1) / 3) % 6561 + 6561))
        (krasikovWeight (((2 * (m % 19683).toNat - 1) / 3) % 6561 + 13122))) ≤
      krasikovWeight ((((2 * m - 1) / 3) % 19683).toNat) := by
  set u := ((2 * (m % 19683).toNat - 1) / 3) % 6561
  set rb := (((2 * m - 1) / 3) % 19683).toNat
  have hcases : rb = u ∨ rb = u + 6561 ∨ rb = u + 13122 := by omega
  rcases hcases with h | h | h
  · rw [h]
    exact min_le_left _ _
  · rw [h]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  · rw [h]
    exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- Uniform base-factor bound: for every integer $m$ with $3 \nmid m$,
$(12 \cdot 10^{16})^{-1} w(m \bmod 19{,}683) \cdot 2^{81/100} \le 1$. -/
theorem krasikovWeight_base_rpow_le {m : ℤ} (hm3 : m % 3 ≠ 0) :
    (1 / 120000000000000000 : ℝ) * (krasikovWeight (m % 19683).toNat : ℝ) *
      (2 : ℝ) ^ (81 / 100 : ℝ) ≤ 1 := by
  have hrpow_le : (2 : ℝ) ^ (81 / 100 : ℝ) ≤ 2 := by
    calc
      (2 : ℝ) ^ (81 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hr3 : (m % 19683).toNat % 3 ≠ 0 := by omega
  have hw_le : (krasikovWeight (m % 19683).toNat : ℝ) ≤ 60000000000000000 := by
    exact_mod_cast (krasikovWeight_bounds hr3).2
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (81 / 100 : ℝ)]

private theorem abs_two_mul_neg_rpow {m : ℤ} (hm_ne : m ≠ 0) :
    |(2 * m : ℝ)| ^ (-(81 / 100 : ℝ)) =
      (2 : ℝ) ^ (-(81 / 100 : ℝ)) * |(m : ℝ)| ^ (-(81 / 100 : ℝ)) := by
  have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm_ne)
  have h2m : |(2 * m : ℝ)| = 2 * |(m : ℝ)| := by
    rw [abs_mul]
    norm_num
  rw [h2m, Real.mul_rpow (by norm_num) hm_pos.le]

/-- Non-branching weighted height-power bound: when $(m \bmod 19683) \bmod 9 \notin \{2, 8\}$ and
$3 \nmid m$, $w(m \bmod 3^9) |m|^{-81/100} \le w(2m \bmod 3^9) |2m|^{-81/100}$. -/
theorem krasikovWeight_even_rpow_le {m : ℤ} (hm3 : m % 3 ≠ 0)
    (hnb : ¬ ((m % 19683).toNat % 9 = 2 ∨ (m % 19683).toNat % 9 = 8)) :
    (krasikovWeight (m % 19683).toNat : ℝ) * |(m : ℝ)| ^ (-(81 / 100 : ℝ)) ≤
      (krasikovWeight (((2 * m) % 19683).toNat) : ℝ) * |(2 * m : ℝ)| ^ (-(81 / 100 : ℝ)) := by
  let r := (m % 19683).toNat
  have hr_lt : r < 19683 := by omega
  have hr3 : r % 3 ≠ 0 := by omega
  have hnat := krasikovWeight_dual_le hr_lt hr3
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnb), Nat.add_zero] at hnat
  have hreal : (10000 : ℝ) * (krasikovWeight r : ℝ) ≤
      5703 * (krasikovWeight ((2 * r) % 19683) : ℝ) := by
    exact_mod_cast hnat
  have hw_le : (krasikovWeight r : ℝ) ≤
      (2 : ℝ) ^ (-(81 / 100 : ℝ)) * (krasikovWeight ((2 * r) % 19683) : ℝ) := by
    have h1 : (krasikovWeight r : ℝ) ≤
        (5703 / 10000 : ℝ) * (krasikovWeight ((2 * r) % 19683) : ℝ) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      rat_le_two_rpow_neg_eighty_one_hundredths (by positivity))
  have hm_ne : m ≠ 0 := by omega
  rw [toNat_two_mul_mod, abs_two_mul_neg_rpow hm_ne]
  have hmul := mul_le_mul_of_nonneg_right hw_le
    (by positivity : 0 ≤ |(m : ℝ)| ^ (-(81 / 100 : ℝ)))
  linarith

/-- Branching weighted height-power bound: when $|m| \ge 500$ and
$(m \bmod 19683) \bmod 9 \in \{2, 8\}$, the sum of the weighted inverse height powers at $2m$ and
$(2m - 1) / 3$ dominates $w(m \bmod 3^9) |m|^{-81/100}$. -/
theorem krasikovWeight_branch_rpow_le {m : ℤ} (hm500 : 500 ≤ |m|)
    (hbr : (m % 19683).toNat % 9 = 2 ∨ (m % 19683).toNat % 9 = 8) :
    (krasikovWeight (m % 19683).toNat : ℝ) * |(m : ℝ)| ^ (-(81 / 100 : ℝ)) ≤
      (krasikovWeight (((2 * m) % 19683).toNat) : ℝ) * |(2 * m : ℝ)| ^ (-(81 / 100 : ℝ)) +
        (krasikovWeight ((((2 * m - 1) / 3) % 19683).toNat) : ℝ) *
          |(((2 * m - 1) / 3 : ℤ) : ℝ)| ^ (-(81 / 100 : ℝ)) := by
  let r := (m % 19683).toNat
  set b : ℤ := (2 * m - 1) / 3
  have hr_lt : r < 19683 := by omega
  have hr3 : r % 3 ≠ 0 := by omega
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm_ne)
  obtain ⟨hb_pos, hb_le⟩ := odd_collatz_preimage_abs_le hm500 hbr
  have hnat := krasikovWeight_dual_le hr_lt hr3
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbr h)] at hnat
  have hmin := min_le_odd_preimage_weight hbr
  have hnat' : 10000 * krasikovWeight r ≤
      5703 * krasikovWeight ((2 * r) % 19683) + 13876 * krasikovWeight ((b % 19683).toNat) :=
    le_trans hnat (Nat.add_le_add_left (Nat.mul_le_mul_left 13876 hmin) _)
  have hreal : (10000 : ℝ) * (krasikovWeight r : ℝ) ≤
      5703 * (krasikovWeight ((2 * r) % 19683) : ℝ) +
        13876 * (krasikovWeight ((b % 19683).toNat) : ℝ) := by
    exact_mod_cast hnat'
  have hw_le : (krasikovWeight r : ℝ) ≤
      (2 : ℝ) ^ (-(81 / 100 : ℝ)) * (krasikovWeight ((2 * r) % 19683) : ℝ) +
        (1500 / 1001 : ℝ) ^ (81 / 100 : ℝ) * (krasikovWeight ((b % 19683).toNat) : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right rat_le_two_rpow_neg_eighty_one_hundredths
      (by positivity : 0 ≤ (krasikovWeight ((2 * r) % 19683) : ℝ))
    have h3 := mul_le_mul_of_nonneg_right rat_le_ratio_rpow_eighty_one_hundredths
      (by positivity : 0 ≤ (krasikovWeight ((b % 19683).toNat) : ℝ))
    linarith
  have hinv_odd : (1500 / 1001 : ℝ) * |(m : ℝ)|⁻¹ ≤ |(b : ℝ)|⁻¹ := by
    have hprod_pos : 0 < |(m : ℝ)| * |(b : ℝ)| := mul_pos hm_pos hb_pos
    refine le_of_mul_le_mul_right ?_ hprod_pos
    have h1 : ((1500 / 1001 : ℝ) * |(m : ℝ)|⁻¹) * (|(m : ℝ)| * |(b : ℝ)|) =
        (1500 / 1001 : ℝ) * |(b : ℝ)| := by
      rw [mul_assoc, inv_mul_cancel_left₀ hm_pos.ne']
    have h2 : |(b : ℝ)|⁻¹ * (|(m : ℝ)| * |(b : ℝ)|) = |(m : ℝ)| := by
      rw [mul_comm |(m : ℝ)| |(b : ℝ)|, inv_mul_cancel_left₀ hb_pos.ne']
    rw [h1, h2]
    linarith
  have hrpow_odd :
      (1500 / 1001 : ℝ) ^ (81 / 100 : ℝ) * |(m : ℝ)| ^ (-(81 / 100 : ℝ)) ≤
        |(b : ℝ)| ^ (-(81 / 100 : ℝ)) := by
    rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hb_pos.le, ← Real.inv_rpow hm_pos.le,
      ← Real.inv_rpow hb_pos.le, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hinv_odd (by norm_num)
  rw [toNat_two_mul_mod, abs_two_mul_neg_rpow hm_ne]
  have hmul1 := mul_le_mul_of_nonneg_right hw_le
    (by positivity : 0 ≤ |(m : ℝ)| ^ (-(81 / 100 : ℝ)))
  have hmul2 := mul_le_mul_of_nonneg_left hrpow_odd
    (by positivity : 0 ≤ (krasikovWeight ((b % 19683).toNat) : ℝ))
  linarith

end PaperLib.NumberTheory.Collatz

end
