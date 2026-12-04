/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős's Modulo-4 Refinement of Bertrand's Postulate

This module proves Erdős's (1935) modulo-$4$ refinement of Bertrand's postulate under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for both odd residue classes
$p \equiv 3 \pmod 4$ and $p \equiv 1 \pmod 4$, together with complete dyadic half-window
classifications across all natural numbers.

## Main definitions

- `Chebyshev.psiModFour`: Chebyshev's $\psi$ function restricted to $n \equiv r \pmod 4$.
- `Chebyshev.thetaModFour`: Chebyshev's $\theta$ function restricted to primes $p \equiv r \pmod 4$.

## Main results

- **Modulo-4 Chebyshev API**: `Chebyshev.psiModFour_def`, `Chebyshev.thetaModFour_def`,
  `Chebyshev.psiModFour_mod`, `Chebyshev.thetaModFour_mod`,
  `Chebyshev.psiModFour_eq_zero_of_lt_two`, `Chebyshev.thetaModFour_eq_zero_of_lt_two`,
  `Chebyshev.psiModFour_nonneg`, `Chebyshev.thetaModFour_nonneg`, `Chebyshev.psiModFour_mono`,
  `Chebyshev.thetaModFour_mono`, `Chebyshev.psiModFour_sub_thetaModFour_eq_sum_not_prime`,
  `Chebyshev.thetaModFour_le_psiModFour`, `Chebyshev.psiModFour_sub_thetaModFour_le`,
  `Chebyshev.psiModFour_one_add_three_le`, `Chebyshev.psiModFour_one_add_three_ge`,
  `Chebyshev.exists_prime_mod_four_in_Ioc_of_thetaModFour_lt`.
- **Explicit Chebyshev and $\chi_4$ discrepancy bounds**: `Chebyshev.psi_ge_of_one_le`,
  `Chebyshev.psi_le_linear_add_log`, `Chebyshev.abs_psiModFour_one_sub_three_le`,
  `Chebyshev.thetaModFour_half_lt_of_ge`.
- **Erdős's modulo-4 Bertrand theorems and sharpness**:
  `Nat.exists_prime_mod_four_eq_three_lt_two_mul`,
  `Nat.exists_prime_mod_four_eq_three_in_half_window`,
  `Nat.exists_prime_mod_four_eq_three_in_half_window_iff`,
  `Nat.not_exists_prime_mod_four_eq_three_in_half_window_six`,
  `Nat.exists_prime_mod_four_eq_one_lt_two_mul`,
  `Nat.exists_prime_mod_four_eq_one_in_half_window`,
  `Nat.exists_prime_mod_four_eq_one_in_half_window_iff`,
  `Nat.not_exists_prime_mod_four_eq_one_in_half_window_twelve`.

## References

* P. Erdős, *Über die Primzahlen gewisser arithmetischer Reihen* (1935), Math. Z.
* R. Breusch, *Zur Verallgemeinerung des Bertrandschen Postulates, daß zwischen $x$ und $2x$
  stets Primzahlen liegen* (1932), Math. Z.
* P. L. Chebyshev, *Mémoire sur les nombres premiers* (1852), J. Math. Pures Appl.
* N. Costa Pereira, *Elementary estimates for the Chebyshev function $\psi(x)$ and for the
  Möbius function $M(x)$* (1989), Acta Arith.

## Tags

Bertrand's postulate, Chebyshev functions, primes in arithmetic progressions, analytic number theory
-/

public section

namespace Chebyshev

/-! ### Modulo-4 Chebyshev Functions -/

/-- The Chebyshev $\psi$ function restricted to positive integers $n \le x$ congruent to $r$
modulo $4$. -/
@[expose]
noncomputable def psiModFour (r : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 4 = r % 4, ArithmeticFunction.vonMangoldt n

/-- Definitional expansion of `Chebyshev.psiModFour`. -/
theorem psiModFour_def (r : ℕ) (x : ℝ) :
    psiModFour r x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 4 = r % 4, ArithmeticFunction.vonMangoldt n :=
  rfl

/-- The Chebyshev $\theta$ function restricted to primes $p \le x$ congruent to $r$ modulo $4$. -/
@[expose]
noncomputable def thetaModFour (r : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % 4 = r % 4, Real.log p

/-- Definitional expansion of `Chebyshev.thetaModFour`. -/
theorem thetaModFour_def (r : ℕ) (x : ℝ) :
    thetaModFour r x = ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % 4 = r % 4, Real.log p := rfl

@[simp, grind =]
theorem psiModFour_mod (r : ℕ) (x : ℝ) : psiModFour (r % 4) x = psiModFour r x := by
  simp [psiModFour_def]

@[simp, grind =]
theorem thetaModFour_mod (r : ℕ) (x : ℝ) : thetaModFour (r % 4) x = thetaModFour r x := by
  simp [thetaModFour_def]

/-- For $x < 2$, `Chebyshev.psiModFour r x` vanishes since $\Lambda(1) = 0$. -/
@[simp, grind =]
theorem psiModFour_eq_zero_of_lt_two {r : ℕ} {x : ℝ} (hx : x < 2) : psiModFour r x = 0 := by
  rw [psiModFour_def]; refine Finset.sum_eq_zero fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
  have hn2 : n < 2 := by exact_mod_cast lt_of_le_of_lt ((Nat.le_floor_iff' hn.1.1.ne').mp hn.1.2) hx
  obtain rfl : n = 1 := by omega
  exact ArithmeticFunction.vonMangoldt_apply_one

/-- For $x < 2$, `Chebyshev.thetaModFour r x` vanishes since no prime satisfies $p < 2$. -/
@[simp, grind =]
theorem thetaModFour_eq_zero_of_lt_two {r : ℕ} {x : ℝ} (hx : x < 2) : thetaModFour r x = 0 := by
  rw [thetaModFour_def]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hlt : (p : ℝ) < 2 := lt_of_le_of_lt ((Nat.le_floor_iff' hp.1.1.ne').mp hp.1.2) hx
  exact absurd (by exact_mod_cast hp.2.1.two_le : (2 : ℝ) ≤ p) hlt.not_ge

/-- Nonnegativity of `Chebyshev.psiModFour`. -/
theorem psiModFour_nonneg (r : ℕ) (x : ℝ) : 0 ≤ psiModFour r x :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Nonnegativity of `Chebyshev.thetaModFour`. -/
theorem thetaModFour_nonneg (r : ℕ) (x : ℝ) : 0 ≤ thetaModFour r x :=
  Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p

/-- Monotonicity of `Chebyshev.psiModFour r` on $\mathbb{R}$. -/
@[gcongr]
theorem psiModFour_mono (r : ℕ) : Monotone (psiModFour r) := fun _ _ hxy ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)))
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Monotonicity of `Chebyshev.thetaModFour r` on $\mathbb{R}$. -/
@[gcongr]
theorem thetaModFour_mono (r : ℕ) : Monotone (thetaModFour r) := fun _ _ hxy ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)))
    fun p _ _ ↦ Real.log_natCast_nonneg p

/-- The difference `psiModFour r x - thetaModFour r x` equals the sum of $\Lambda(n)$ over
non-prime positive integers $n \le x$ with $n \equiv r \pmod 4$. -/
theorem psiModFour_sub_thetaModFour_eq_sum_not_prime (r : ℕ) (x : ℝ) :
    psiModFour r x - thetaModFour r x =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬n.Prime ∧ n % 4 = r % 4,
        ArithmeticFunction.vonMangoldt n := by
  rw [psiModFour_def, thetaModFour_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hp : n.Prime <;> by_cases hm : n % 4 = r % 4 <;>
    simp [hp, hm, ArithmeticFunction.vonMangoldt_apply_prime]

/-- `Chebyshev.thetaModFour` is bounded above by `Chebyshev.psiModFour`. -/
theorem thetaModFour_le_psiModFour (r : ℕ) (x : ℝ) : thetaModFour r x ≤ psiModFour r x := by
  rw [← sub_nonneg, psiModFour_sub_thetaModFour_eq_sum_not_prime]
  exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- The prime-power excess in any residue class modulo $4$ is bounded above by
`Chebyshev.psi x - Chebyshev.theta x`. -/
theorem psiModFour_sub_thetaModFour_le (r : ℕ) (x : ℝ) :
    psiModFour r x - thetaModFour r x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [psiModFour_sub_thetaModFour_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩

private lemma psiModFour_one_add_three_eq_odd (x : ℝ) : psiModFour 1 x + psiModFour 3 x =
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 2 = 1, ArithmeticFunction.vonMangoldt n := by
  rw [psiModFour_def, psiModFour_def, show (1 : ℕ) % 4 = 1 from rfl,
    show (3 : ℕ) % 4 = 3 from rfl, ← Finset.sum_union]
  · congr 1; ext n; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  · rw [Finset.disjoint_filter]; intro _ _ _ _; omega

/-- The sum of the two odd modulo-$4$ Chebyshev $\psi$ functions is at most `Chebyshev.psi x`. -/
theorem psiModFour_one_add_three_le (x : ℝ) :
    psiModFour 1 x + psiModFour 3 x ≤ Chebyshev.psi x := by
  rw [psiModFour_one_add_three_eq_odd, Chebyshev.psi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- For $x \ge 1$, removing powers of $2$ from `Chebyshev.psi x` loses at most $\log x$. -/
theorem psiModFour_one_add_three_ge {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Real.log x ≤ psiModFour 1 x + psiModFour 3 x := by
  rw [psiModFour_one_add_three_eq_odd]
  have hsplit : Chebyshev.psi x =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with n % 2 = 1, ArithmeticFunction.vonMangoldt n) +
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬(n % 2 = 1), ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi, Finset.sum_filter_add_sum_filter_not]
  suffices heven : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬(n % 2 = 1), ArithmeticFunction.vonMangoldt n) ≤
      Real.log x by linarith
  let L := Nat.log 2 ⌊x⌋₊
  have hsub : ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬(n % 2 = 1))).filter IsPrimePow ⊆
      (Finset.Icc 1 L).image (2 ^ ·) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_Ioc, isPrimePow_nat_iff] at hn
    obtain ⟨⟨⟨_, hnx⟩, heven⟩, p, k, hp, hk, rfl⟩ := hn
    obtain rfl : p = 2 := (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by omega : 2 ∣ p ^ k))
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le Nat.one_lt_two hnx⟩, rfl⟩
  have himg : ∑ n ∈ (Finset.Icc 1 L).image (2 ^ ·), ArithmeticFunction.vonMangoldt n =
      (L : ℝ) * Real.log 2 := by
    rw [Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective le_rfl hab,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by linarith [Finset.mem_Icc.mp hk]),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]]; simp
  have hfl_ne : ⌊x⌋₊ ≠ 0 := by have := (Nat.one_le_floor_iff x).mpr hx; omega
  have hpow_le : ((2 ^ L : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl_ne)).trans (Nat.floor_le (by linarith))
  calc
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with ¬(n % 2 = 1), ArithmeticFunction.vonMangoldt n)
        ≤ ∑ n ∈ (Finset.Icc 1 L).image (2 ^ ·), ArithmeticFunction.vonMangoldt n := by
          rw [← Finset.sum_filter_of_ne fun _ _ hne ↦
            ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((2 ^ L : ℕ) : ℝ) := by rw [himg, Nat.cast_pow, Real.log_pow]; norm_num
    _ ≤ Real.log x := Real.log_le_log (by positivity) hpow_le

/-- If `thetaModFour r y < thetaModFour r x` with $y \ge 0$, there exists a prime $p$ with
$p \equiv r \pmod 4$ and $y < p \le x$. -/
theorem exists_prime_mod_four_in_Ioc_of_thetaModFour_lt {r : ℕ} {y x : ℝ} (hy : 0 ≤ y)
    (hlt : thetaModFour r y < thetaModFour r x) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = r % 4 ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hx2 : 2 ≤ x := le_of_not_gt fun hx2 ↦ by
    rw [thetaModFour_eq_zero_of_lt_two hx2] at hlt; exact hlt.not_ge (thetaModFour_nonneg r y)
  by_contra! hno; refine hlt.not_ge ?_
  rw [thetaModFour_def, thetaModFour_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ Real.log_natCast_nonneg p
  intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hp.1.2
  exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr
    (le_of_not_gt fun hy_lt ↦ (hno p hp.2.1 hp.2.2 hy_lt).not_ge hpx)⟩, hp.2⟩

/-! ### Hyperbolic Divisor Sums and Periodic Monotonic Pairing -/

private lemma sum_mul_log_eq_sum_div (g : ℕ → ℝ) (hg : ∀ a b, g (a * b) = g a * g b) (y : ℝ) :
    ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, g k * Real.log (k : ℝ) =
      ∑ m ∈ Finset.Ioc 0 ⌊y⌋₊,
        g m * ∑ d ∈ Finset.Ioc 0 ⌊y / (m : ℝ)⌋₊, g d * ArithmeticFunction.vonMangoldt d := by
  set N := ⌊y⌋₊
  simp_rw [Nat.floor_div_natCast]
  have hlhs : (∑ k ∈ Finset.Ioc 0 N, g k * Real.log (k : ℝ)) =
      ∑ p ∈ (Finset.Ioc 0 N).sigma Nat.divisors, g p.1 * ArithmeticFunction.vonMangoldt p.2 := by
    simp_rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]; rw [Finset.sum_sigma']
  have hrhs : (∑ m ∈ Finset.Ioc 0 N,
        g m * ∑ d ∈ Finset.Ioc 0 (N / m), g d * ArithmeticFunction.vonMangoldt d) =
      ∑ q ∈ (Finset.Ioc 0 N).sigma (fun m ↦ Finset.Ioc 0 (N / m)),
        g q.1 * (g q.2 * ArithmeticFunction.vonMangoldt q.2) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 / p.2, p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hk_pos, hk_le⟩, hd_dvd, _⟩ := hp
    have hmul : k / d * d = k := Nat.div_mul_cancel hd_dvd
    have hq_pos : 0 < k / d := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul; omega
    exact ⟨⟨hq_pos, (Nat.div_le_self k d).trans hk_le⟩, Nat.pos_of_dvd_of_pos hd_dvd hk_pos,
      (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm, hmul]; exact hk_le)⟩
  · rintro ⟨m, d⟩ hq; simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨hm_pos, _⟩, hd_pos, hd_le⟩ := hq; have hmd_pos := Nat.mul_pos hm_pos hd_pos
    exact ⟨⟨hmd_pos, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm_pos).mp hd_le⟩,
      dvd_mul_left d m, hmd_pos.ne'⟩
  · rintro ⟨k, d⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only; congr 1; exact Nat.div_mul_cancel hp.2.1
  · rintro ⟨m, d⟩ hq; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hq
    dsimp only; congr 1; exact Nat.mul_div_cancel m hq.2.1
  · rintro ⟨k, d⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only; conv_lhs => rw [← Nat.div_mul_cancel hp.2.1]
    rw [hg, mul_assoc]

private lemma sum_Ioc_floor_div_eq_filter_dvd {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ) (F : ℝ → ℝ) (x : ℝ) :
    ∑ k ∈ Finset.Ioc 0 ⌊x / (d : ℝ)⌋₊, w (d * k) * F ((x / (d : ℝ)) / (k : ℝ)) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with d ∣ m, w m * F (x / (m : ℝ)) := by
  refine Finset.sum_nbij' (d * ·) (· / d) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
    rw [Nat.floor_div_natCast] at hk
    exact ⟨⟨Nat.mul_pos hd hk.1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hk.2⟩,
      dvd_mul_right d k⟩
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    obtain ⟨⟨hm_pos, hm_le⟩, hdvd⟩ := hm; have hm_eq := Nat.mul_div_cancel' hdvd
    have hq_pos : 0 < m / d := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hm_eq; omega
    rw [Nat.floor_div_natCast]; exact ⟨hq_pos, Nat.div_le_div_right hm_le⟩
  · exact fun k _ ↦ Nat.mul_div_cancel_left k hd
  · exact fun m hm ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
  · exact fun _ _ ↦ by rw [div_div, ← Nat.cast_mul]

private def pairFinset : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (u, v) :: tl => insert u (insert v (pairFinset tl))

private def validPairs (w : ℕ → ℤ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (u, v) :: tl => decide (u ≠ v) && decide (u ∉ pairFinset tl) && decide (v ∉ pairFinset tl) &&
      decide (1 ≤ u) && decide (u ≤ v) && decide (w u = 1) && decide (w v = -1) && validPairs w tl

private lemma sum_pairFinset_nonneg {w : ℕ → ℤ} {L : List (ℕ × ℕ)} (hvalid : validPairs w L)
    {F : ℕ → ℝ} (hF : ∀ {u v : ℕ}, 1 ≤ u → u ≤ v → F v ≤ F u) (shift : ℕ) :
    0 ≤ ∑ r ∈ pairFinset L, (w r : ℝ) * F (shift + r) := by
  induction L with
  | nil => simp [pairFinset]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩; simp only [validPairs, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨⟨⟨⟨⟨⟨huv, hu_mem⟩, hv_mem⟩, hu1⟩, huv_le⟩, hwu⟩, hwv⟩, htl⟩ := hvalid
    rw [pairFinset, Finset.sum_insert (by simp [huv, hu_mem]), Finset.sum_insert hv_mem, hwu, hwv]
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    linarith [hF (by omega : 1 ≤ shift + u) (by omega : shift + u ≤ shift + v), ih htl]

private lemma sum_periodic_ge_of_pairs {P a : ℕ} (w : ℕ → ℤ) (hw : ∀ k r, w (P * k + r) = w r)
    {f : ℝ → ℝ} (hf_mono : Monotone f) (hf0 : ∀ t < 1, f t = 0) (x : ℝ) {M : ℕ}
    (hN : ⌊x⌋₊ ≤ P * M + a) (L : List (ℕ × ℕ))
    (hset : (Finset.Ioc a (a + P)).filter (fun r ↦ w r ≠ 0) = pairFinset L)
    (hvalid : validPairs w L) :
    (∑ r ∈ (Finset.Ioc 0 a).filter (fun r ↦ w r ≠ 0), (w r : ℝ) * f (x / (r : ℝ))) ≤
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w m : ℝ) * f (x / (m : ℝ)) := by
  let F : ℕ → ℝ := fun m ↦ f (x / (m : ℝ))
  have hF : ∀ {u v : ℕ}, 1 ≤ u → u ≤ v → F v ≤ F u := fun {u v} hu huv ↦ by
    dsimp only [F]
    rcases le_or_gt x 0 with hx | hx
    · rw [hf0 _ (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg v))
          zero_lt_one),
        hf0 _ (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg u)) zero_lt_one)]
    · exact hf_mono (div_le_div_of_nonneg_left hx.le (by exact_mod_cast hu) (by exact_mod_cast huv))
  have hind : ∀ K : ℕ, (∑ m ∈ Finset.Ioc 0 a, (w m : ℝ) * F m) ≤
      ∑ m ∈ Finset.Ioc 0 (P * K + a), (w m : ℝ) * F m := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      have hPK : P * (K + 1) + a = P * K + a + P := by ring
      have hunion : Finset.Ioc 0 (P * K + a + P) =
          Finset.Ioc 0 (P * K + a) ∪ Finset.Ioc (P * K + a) (P * K + a + P) :=
        (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (P * K + a)) (by omega)).symm
      rw [hPK, hunion, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
      have hstep : (∑ m ∈ Finset.Ioc (P * K + a) (P * K + a + P), (w m : ℝ) * F m) =
          ∑ r ∈ (Finset.Ioc a (a + P)).filter (fun r ↦ w r ≠ 0), (w r : ℝ) * F (P * K + r) := by
        rw [← Finset.sum_filter_of_ne (s := Finset.Ioc (P * K + a) (P * K + a + P))
          (p := fun m ↦ w m ≠ 0) (fun _ _ hne hc ↦ hne (by rw [hc, Int.cast_zero, zero_mul]))]
        refine Finset.sum_nbij' (· - P * K) (P * K + ·) ?_ ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
          exact ⟨⟨by omega, by omega⟩, by
            rw [← hw K (m - P * K), show P * K + (m - P * K) = m by omega]; exact hm.2⟩
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢
          exact ⟨⟨by omega, by omega⟩, by rw [hw]; exact hr.2⟩
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm; omega
        · intro _ _; omega
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
          rw [← hw K (m - P * K), show P * K + (m - P * K) = m by omega]
      rw [hstep, hset]; linarith [sum_pairFinset_nonneg hvalid hF (P * K)]
  have hext : (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (w m : ℝ) * F m) =
      ∑ m ∈ Finset.Ioc 0 (P * M + a), (w m : ℝ) * F m := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) fun m hm hnot ↦ ?_
    simp only [Finset.mem_Ioc] at hm hnot
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1
    have hxm : x < (m : ℝ) := if hx : x < 0 then hx.trans hm_pos else Nat.lt_of_floor_lt (by omega)
    dsimp only [F]; rw [hf0 _ ((div_lt_one hm_pos).mpr hxm), mul_zero]
  have hinit : (∑ r ∈ (Finset.Ioc 0 a).filter (fun r ↦ w r ≠ 0), (w r : ℝ) * F r) =
      ∑ m ∈ Finset.Ioc 0 a, (w m : ℝ) * F m :=
    Finset.sum_filter_of_ne fun _ _ hne hc ↦ hne (by rw [hc, Int.cast_zero, zero_mul])
  dsimp only [F] at hext hinit hind; rw [hinit, hext]; exact hind M

/-! ### Chebyshev's 30-adic Combination and Explicit `ψ(x)` Bounds -/

private noncomputable def chebT (y : ℝ) : ℝ := ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log (k : ℝ)

private noncomputable def chebV (x : ℝ) : ℝ :=
  chebT x - chebT (x / 2) - chebT (x / 3) - chebT (x / 5) + chebT (x / 30)

private def chebCoeffInt (m : ℕ) : ℤ :=
  1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

private lemma chebCoeffInt_periodic (k r : ℕ) : chebCoeffInt (30 * k + r) = chebCoeffInt r := by
  simp only [chebCoeffInt, show (2 ∣ 30 * k + r) ↔ 2 ∣ r by omega,
    show (3 ∣ 30 * k + r) ↔ 3 ∣ r by omega, show (5 ∣ 30 * k + r) ↔ 5 ∣ r by omega,
    show (30 ∣ 30 * k + r) ↔ 30 ∣ r by omega]

private lemma chebV_eq_sum_psi (x : ℝ) :
    chebV x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (chebCoeffInt m : ℝ) * Chebyshev.psi (x / (m : ℝ)) := by
  have hT : ∀ y : ℝ, chebT y = ∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, Chebyshev.psi (y / (m : ℝ)) := fun y ↦ by
    simpa [chebT, Chebyshev.psi] using
      sum_mul_log_eq_sum_div (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ (one_mul 1).symm) y
  have hTd : ∀ {d : ℕ}, 0 < d →
      chebT (x / (d : ℝ)) = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with d ∣ m, Chebyshev.psi (x / (m : ℝ)) :=
    fun hd ↦ by rw [hT]; simpa using sum_Ioc_floor_div_eq_filter_dvd hd (fun _ ↦ 1) Chebyshev.psi x
  rw [chebV, hT x, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, hTd (by decide),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hTd (by decide),
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, hTd (by decide),
    show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, hTd (by decide),
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [chebCoeffInt, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ite, Int.cast_zero]
  by_cases d2 : 2 ∣ m <;> by_cases d3 : 3 ∣ m <;> by_cases d5 : 5 ∣ m <;>
    by_cases d30 : 30 ∣ m <;> simp [d2, d3, d5, d30] <;> ring

private lemma chebV_ge_psi_sub_psi_div_six (x : ℝ) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebV x := by
  rw [chebV_eq_sum_psi]
  have h := sum_periodic_ge_of_pairs (P := 30) (a := 6) chebCoeffInt chebCoeffInt_periodic
    Chebyshev.psi_mono (fun _ ht ↦ Chebyshev.psi_eq_zero_of_lt_two (by linarith)) x
    (M := ⌊x⌋₊ + 1) (by omega)
    [(7, 10), (11, 12), (13, 15), (17, 18), (19, 20), (23, 24), (29, 30), (31, 36)]
    (by decide) (by decide)
  rw [show (Finset.Ioc 0 6).filter (fun r ↦ chebCoeffInt r ≠ 0) = {1, 6} by decide] at h
  simp only [Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, show chebCoeffInt 1 = 1 by decide, show chebCoeffInt 6 = -1 by decide,
    Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Nat.cast_one, div_one, Nat.cast_ofNat] at h
  linarith

private lemma chebV_le_psi (x : ℝ) : chebV x ≤ Chebyshev.psi x := by
  have h := sum_periodic_ge_of_pairs (P := 30) (a := 1) (fun m ↦ -chebCoeffInt m)
    (fun k r ↦ by simp [chebCoeffInt_periodic]) Chebyshev.psi_mono
    (fun _ ht ↦ Chebyshev.psi_eq_zero_of_lt_two (by linarith)) x (M := ⌊x⌋₊ + 1) (by omega)
    [(6, 7), (10, 11), (12, 13), (15, 17), (18, 19), (20, 23), (24, 29), (30, 31)]
    (by decide) (by decide)
  rw [show (Finset.Ioc 0 1).filter (fun r ↦ -chebCoeffInt r ≠ 0) = {1} by decide] at h
  simp only [Finset.sum_singleton, show chebCoeffInt 1 = 1 by decide, Int.cast_neg, Int.cast_one,
    neg_mul, Finset.sum_neg_distrib, Nat.cast_one, div_one] at h
  rw [chebV_eq_sum_psi]; linarith

private lemma sum_Ioc_log_bounds (n : ℕ) :
    (1 ≤ n → (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ ∑ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ)) ∧
      ∑ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ) ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [zero_add, show Finset.Ioc 0 1 = {1} by decide]; simp
    · rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]
      have ih1 := ih.1 (by omega); have ih2 := ih.2
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hl1 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)) hk_pos.le
      have hl2 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)) hk1_pos.le
      rw [Real.log_div hk1_pos.ne' hk_pos.ne', show (k : ℝ) * (((k + 1 : ℕ) : ℝ) / k - 1) = 1 by
        field_simp [hk_pos.ne']; push_cast; ring] at hl1
      rw [Real.log_div hk_pos.ne' hk1_pos.ne',
        show ((k + 1 : ℕ) : ℝ) * (k / (k + 1 : ℕ) - 1) = -1 by
          field_simp [hk1_pos.ne']; push_cast; ring] at hl2
      push_cast at hl1 hl2 ⊢; exact ⟨fun _ ↦ by linarith, by linarith⟩

private noncomputable def stirlingMain (y : ℝ) : ℝ := y * Real.log y - y + 1

private lemma stirlingMain_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ stirlingMain y := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hy)) hy.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hy.ne', mul_one] at h
  dsimp only [stirlingMain]; linarith

private lemma stirlingMain_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    stirlingMain a ≤ stirlingMain b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)) ha_pos.le
  have h2 := mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_sub_one_of_pos (inv_pos.mpr hb_pos))) (sub_nonneg.mpr hab)
  rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1; rw [Real.log_inv] at h2
  have halg : (b - a) * -(b⁻¹ - 1) + a * -(a / b - 1) - (b - a) = (b - a) * (a - 1) / b := by
    field_simp [hb_pos.ne']; ring
  have hnn : 0 ≤ (b - a) * (a - 1) / b :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)) hb_pos.le
  dsimp only [stirlingMain]; linarith

private lemma stirlingMain_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    stirlingMain b - stirlingMain a ≤ (b - a) * Real.log b := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb_pos ha)) ha.le
  rw [Real.log_div hb_pos.ne' ha.ne', show a * (b / a - 1) = b - a by field_simp [ha.ne']] at hmul
  dsimp only [stirlingMain]; linarith

private lemma chebT_bounds_of_pos {y : ℝ} (hy : 0 < y) :
    stirlingMain y - max (Real.log y) 0 - 1 ≤ chebT y ∧
      chebT y ≤ stirlingMain y + max (Real.log y) 0 ∧
      (1 ≤ y → stirlingMain y - Real.log y ≤ chebT y) := by
  rcases lt_or_ge y 1 with hy1 | hy1
  · have hT0 : chebT y = 0 := by simp [chebT, Nat.floor_eq_zero.mpr hy1]
    have hlog_np : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1.le
    rw [hT0, max_eq_right hlog_np, sub_zero, add_zero]
    refine ⟨?_, stirlingMain_nonneg hy, fun h ↦ absurd h hy1.not_ge⟩
    dsimp only [stirlingMain]; linarith [mul_nonpos_of_nonneg_of_nonpos hy.le hlog_np]
  · have hm1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy1
    have hm_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.le
    have hy_lt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    rw [max_eq_left (Real.log_nonneg hy1)]
    have hlo : stirlingMain y - Real.log y ≤ chebT y := by
      have hge := (sum_Ioc_log_bounds ⌊y⌋₊).1 hm1
      have hdiff := stirlingMain_sub_le (by exact_mod_cast hm1 : (0 : ℝ) < ⌊y⌋₊) hm_le
      have hgap : (y - (⌊y⌋₊ : ℝ)) * Real.log y ≤ Real.log y := by
        nlinarith [Real.log_nonneg hy1]
      change stirlingMain y - Real.log y ≤ ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log (k : ℝ)
      dsimp only [stirlingMain] at hdiff ⊢; linarith
    refine ⟨by linarith, ?_, fun _ ↦ hlo⟩
    have hle := (sum_Ioc_log_bounds ⌊y⌋₊).2
    have hmono := stirlingMain_mono (by exact_mod_cast hm1) hm_le
    have hlogm := Real.log_le_log (by exact_mod_cast hm1 : (0 : ℝ) < ⌊y⌋₊) hm_le
    change ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log (k : ℝ) ≤ stirlingMain y + Real.log y
    dsimp only [stirlingMain] at hmono ⊢; linarith

private noncomputable def chebConst : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

private lemma chebConst_bounds :
    (921 / 1000 : ℝ) < chebConst ∧ chebConst < 922 / 1000 ∧
      (693147 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 693148 / 1000000 := by
  have hl2_lo : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have hpow : ∀ (a b : ℝ) (m n : ℕ), 0 < a → a ^ m < b ^ n →
      (m : ℝ) * Real.log a < (n : ℝ) * Real.log b := fun a b m n ha h ↦ by
    simpa [Real.log_pow] using Real.log_lt_log (pow_pos ha _) h
  have h3a := hpow 2 3 84 53 two_pos (by norm_num)
  have h3b := hpow 3 2 41 65 (by norm_num) (by norm_num)
  have h5a := hpow 2 5 65 28 two_pos (by norm_num)
  have h5b := hpow 5 2 59 137 (by norm_num) (by norm_num)
  push_cast at h3a h3b h5a h5b; dsimp only [chebConst]
  exact ⟨by linarith, by linarith, hl2_lo, hl2_hi⟩

private lemma max_log_div_le {x d : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ d) :
    max (Real.log (x / d)) 0 ≤ Real.log x :=
  max_le (Real.log_le_log (div_pos (by linarith) (by linarith)) (div_le_self (by linarith) hd))
    (Real.log_nonneg hx)

private lemma chebV_bounds_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    chebConst * x - 5 * Real.log x - 2 ≤ chebV x ∧
      chebV x ≤ chebConst * x + 5 * Real.log x + 2 := by
  have hx0 : 0 < x := by linarith
  have hcomb : stirlingMain x - stirlingMain (x / 2) - stirlingMain (x / 3) -
      stirlingMain (x / 5) + stirlingMain (x / 30) = chebConst * x - 1 := by
    dsimp only [stirlingMain, chebConst]
    rw [Real.log_div hx0.ne' (by norm_num), Real.log_div hx0.ne' (by norm_num),
      Real.log_div hx0.ne' (by norm_num), Real.log_div hx0.ne' (by norm_num),
      show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]; ring
  have h1 := chebT_bounds_of_pos hx0; have h2 := chebT_bounds_of_pos (by positivity : 0 < x / 2)
  have h3 := chebT_bounds_of_pos (by positivity : 0 < x / 3)
  have h5 := chebT_bounds_of_pos (by positivity : 0 < x / 5)
  have h30 := chebT_bounds_of_pos (by positivity : 0 < x / 30)
  have hm1 : max (Real.log x) 0 = Real.log x := max_eq_left (Real.log_nonneg hx)
  have h1_lo := h1.2.2 hx; dsimp only [chebV]
  have hm2 := max_log_div_le hx (by norm_num : (1 : ℝ) ≤ 2)
  have hm3 := max_log_div_le hx (by norm_num : (1 : ℝ) ≤ 3)
  have hm5 := max_log_div_le hx (by norm_num : (1 : ℝ) ≤ 5)
  have hm30 := max_log_div_le hx (by norm_num : (1 : ℝ) ≤ 30)
  exact ⟨by linarith, by linarith⟩

private lemma chebV_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    chebV x ≤ chebConst * x + 5 * max (Real.log x) 0 + 2 := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hT0 : ∀ {y : ℝ}, y < 1 → chebT y = 0 := fun hy ↦ by simp [chebT, Nat.floor_eq_zero.mpr hy]
    have hv0 : chebV x = 0 := by
      dsimp only [chebV]
      rw [hT0 hx1, hT0 (by linarith), hT0 (by linarith), hT0 (by linarith), hT0 (by linarith)]; ring
    rw [hv0]; nlinarith [chebConst_bounds.1, le_max_right (Real.log x) 0]
  · rw [max_eq_left (Real.log_nonneg hx1)]; exact (chebV_bounds_of_one_le hx1).2

/-- Explicit elementary lower bound on `Chebyshev.psi x` for all $x \ge 1$, proved via
Chebyshev's $30$-adic factorial combination. -/
theorem psi_ge_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (921 / 1000 : ℝ) * x - 5 * Real.log x - 2 ≤ Chebyshev.psi x := by
  nlinarith [(chebV_bounds_of_one_le hx).1, chebV_le_psi x, chebConst_bounds.1]

/-- Explicit elementary upper bound on `Chebyshev.psi x` for all $x \ge 1$, obtained by iterating
`Chebyshev.psi t ≤ V(t) + Chebyshev.psi (t / 6)` three times. -/
theorem psi_le_linear_add_log {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (1127 / 1000 : ℝ) * x + 15 * Real.log x + 6 := by
  have hstep1 := chebV_ge_psi_sub_psi_div_six x
  have hstep2 := chebV_ge_psi_sub_psi_div_six (x / 6)
  have hstep3 := chebV_ge_psi_sub_psi_div_six (x / 36)
  rw [div_div, show (6 : ℝ) * 6 = 36 by norm_num] at hstep2
  rw [div_div, show (36 : ℝ) * 6 = 216 by norm_num] at hstep3
  have htail := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ x / 216)
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num] at htail
  obtain ⟨_, hc_hi, _, hl2_hi⟩ := chebConst_bounds
  nlinarith [(chebV_bounds_of_one_le hx).2, chebV_le_of_nonneg (by positivity : 0 ≤ x / 6),
    chebV_le_of_nonneg (by positivity : 0 ≤ x / 36),
    max_log_div_le hx (by norm_num : (1 : ℝ) ≤ 6),
    max_log_div_le hx (by norm_num : (1 : ℝ) ≤ 36)]

/-! ### Dirichlet `χ₄` Twist and Modulo-60 Monotonic Pairing -/

private def chi4Int (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4Int_mod (n : ℕ) : chi4Int (n % 4) = chi4Int n := by simp [chi4Int]

private lemma chi4Int_mul (a b : ℕ) : chi4Int (a * b) = chi4Int a * chi4Int b := by
  have hlt : ∀ u < 4, ∀ v < 4, chi4Int (u * v) = chi4Int u * chi4Int v := by decide
  rw [← chi4Int_mod (a * b), Nat.mul_mod, chi4Int_mod ((a % 4) * (b % 4)),
    hlt (a % 4) (Nat.mod_lt a (by decide)) (b % 4) (Nat.mod_lt b (by decide)),
    chi4Int_mod, chi4Int_mod]

private lemma chi4Int_periodic_four (k r : ℕ) : chi4Int (4 * k + r) = chi4Int r := by simp [chi4Int]

private noncomputable def psiDiff (y : ℝ) : ℝ := psiModFour 1 y - psiModFour 3 y

private lemma psiDiff_eq_sum_chi4 (y : ℝ) :
    psiDiff y = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (chi4Int n : ℝ) * ArithmeticFunction.vonMangoldt n := by
  rw [psiDiff, psiModFour_def, psiModFour_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (1 : ℕ) % 4 = 1 from rfl, show (3 : ℕ) % 4 = 3 from rfl]; dsimp only [chi4Int]
  by_cases hm1 : n % 4 = 1
  · simp [hm1]
  · by_cases hm3 : n % 4 = 3 <;> simp [hm1, hm3]

private noncomputable def logTwistS (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (chi4Int n : ℝ) * Real.log (n : ℝ)

private lemma logTwistS_eq_sum_psiDiff (x : ℝ) :
    logTwistS x = ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (chi4Int m : ℝ) * psiDiff (x / (m : ℝ)) := by
  rw [logTwistS, sum_mul_log_eq_sum_div (fun n ↦ (chi4Int n : ℝ))
    (fun a b ↦ by rw [chi4Int_mul, Int.cast_mul]) x]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [psiDiff_eq_sum_chi4]

private lemma log_nat_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)

private lemma abs_sum_Ioc_chi4_log_le (N : ℕ) :
    |∑ n ∈ Finset.Ioc 0 N, (chi4Int n : ℝ) * Real.log (n : ℝ)| ≤ Real.log (N : ℝ) := by
  let s : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ioc 0 m, (chi4Int n : ℝ) * Real.log (n : ℝ)
  have hs_succ : ∀ m : ℕ, s (m + 1) = s m + (chi4Int (m + 1) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) :=
    fun m ↦ Finset.sum_Ioc_succ_top (Nat.zero_le m) _
  have hr1 : ∀ q, s (4 * q + 1) = s (4 * q) + Real.log ((4 * q + 1 : ℕ) : ℝ) := fun q ↦ by
    rw [hs_succ, chi4Int_periodic_four, show chi4Int 1 = 1 by decide]; push_cast; ring
  have hr2 : ∀ q, s (4 * q + 2) = s (4 * q + 1) := fun q ↦ by
    rw [show 4 * q + 2 = (4 * q + 1) + 1 by omega, hs_succ,
      show (4 * q + 1) + 1 = 4 * q + 2 by omega, chi4Int_periodic_four,
      show chi4Int 2 = 0 by decide]; simp
  have hr3 : ∀ q, s (4 * q + 3) = s (4 * q + 1) - Real.log ((4 * q + 3 : ℕ) : ℝ) := fun q ↦ by
    rw [show 4 * q + 3 = (4 * q + 2) + 1 by omega, hs_succ, hr2,
      show (4 * q + 2) + 1 = 4 * q + 3 by omega, chi4Int_periodic_four,
      show chi4Int 3 = -1 by decide]; push_cast; ring
  have hr4 : ∀ q, s (4 * (q + 1)) = s (4 * q + 3) := fun q ↦ by
    rw [show 4 * (q + 1) = (4 * q + 3) + 1 by omega, hs_succ,
      show (4 * q + 3) + 1 = 4 * q + 4 by omega, chi4Int_periodic_four,
      show chi4Int 4 = 0 by decide]; simp
  have hs4_np : ∀ q, s (4 * q) ≤ 0 := fun q ↦ by
    induction q with
    | zero => simp [s]
    | succ q ih =>
      linarith [hr4 q, hr3 q, hr1 q, log_nat_le (by omega) (by omega : 4 * q + 1 ≤ 4 * q + 3)]
  have hs41_nn : ∀ q, 0 ≤ s (4 * q + 1) := fun q ↦ by
    induction q with
    | zero => simp [s, show Finset.Ioc 0 1 = {1} by decide]
    | succ q ih =>
      linarith [hr1 (q + 1), hr4 q, hr3 q,
        log_nat_le (by omega) (by omega : 4 * q + 3 ≤ 4 * (q + 1) + 1)]
  change |s N| ≤ Real.log (N : ℝ)
  let q := N / 4; have hdiv : N = 4 * q + N % 4 := (Nat.div_add_mod N 4).symm
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with hr | hr | hr | hr
  · rw [hr, add_zero] at hdiv; rw [hdiv]
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0]; simp [s]
    · rw [show q = (q - 1) + 1 by omega]
      have hlog0 := log_nat_le (by omega) (by omega : 4 * (q - 1) + 3 ≤ 4 * (q - 1 + 1))
      exact abs_le.mpr ⟨by linarith [hr4 (q - 1), hr3 (q - 1), hs41_nn (q - 1)],
        by linarith [hs4_np (q - 1 + 1), Real.log_natCast_nonneg (4 * (q - 1 + 1))]⟩
  · rw [hr] at hdiv; rw [hdiv]
    exact abs_le.mpr ⟨by linarith [hs41_nn q, Real.log_natCast_nonneg (4 * q + 1)],
      by linarith [hr1 q, hs4_np q]⟩
  · rw [hr] at hdiv; rw [hdiv]
    have hlog2 := log_nat_le (by omega) (by omega : 4 * q + 1 ≤ 4 * q + 2)
    exact abs_le.mpr ⟨by linarith [hr2 q, hs41_nn q, Real.log_natCast_nonneg (4 * q + 2)],
      by linarith [hr2 q, hr1 q, hs4_np q]⟩
  · rw [hr] at hdiv; rw [hdiv]
    exact abs_le.mpr ⟨by linarith [hr3 q, hs41_nn q],
      by linarith [hr4 q, hs4_np (q + 1), Real.log_natCast_nonneg (4 * q + 3)]⟩

private noncomputable def logTwistU (x : ℝ) : ℝ :=
  logTwistS x + logTwistS (x / 3) - logTwistS (x / 5) - logTwistS (x / 15)

private lemma abs_logTwistU_le {x : ℝ} (hx : 1 ≤ x) : |logTwistU x| ≤ 4 * Real.log x := by
  have hS : ∀ y : ℝ, y ≤ x → |logTwistS y| ≤ Real.log x := fun y hyx ↦ by
    rcases lt_or_ge y 1 with hy1 | hy1
    · rw [logTwistS, Nat.floor_eq_zero.mpr hy1]; simpa using Real.log_nonneg hx
    · exact (abs_sum_Ioc_chi4_log_le ⌊y⌋₊).trans
        (Real.log_le_log (by exact_mod_cast (Nat.one_le_floor_iff y).mpr hy1)
          ((Nat.floor_le (by linarith)).trans hyx))
  dsimp only [logTwistU]
  linarith [hS x le_rfl, hS (x / 3) (by linarith), hS (x / 5) (by linarith),
    hS (x / 15) (by linarith), abs_add_le (logTwistS x) (logTwistS (x / 3)),
    abs_sub (logTwistS x + logTwistS (x / 3)) (logTwistS (x / 5)),
    abs_sub (logTwistS x + logTwistS (x / 3) - logTwistS (x / 5)) (logTwistS (x / 15))]

private def coprimeChi4Int (m : ℕ) : ℤ := if m.Coprime 30 then chi4Int m else 0

private lemma coprimeChi4Int_periodic (k r : ℕ) :
    coprimeChi4Int (60 * k + r) = coprimeChi4Int r := by
  have hcop : (60 * k + r).Coprime 30 ↔ r.Coprime 30 := by
    rw [show 60 * k + r = r + (2 * k) * 30 by ring]
    exact Nat.coprime_add_mul_right_left r 30 (2 * k)
  simp only [coprimeChi4Int, hcop, show chi4Int (60 * k + r) = chi4Int r by
    rw [show 60 * k + r = 4 * (15 * k) + r by ring, chi4Int_periodic_four]]

private def sieveChi4Int (m : ℕ) : ℤ :=
  (1 - (if 3 ∣ m then 1 else 0) - (if 5 ∣ m then 1 else 0) + (if 15 ∣ m then 1 else 0)) * chi4Int m

private lemma sieveChi4Int_eq_coprimeChi4Int (m : ℕ) : sieveChi4Int m = coprimeChi4Int m := by
  have hs_per : ∀ k r, sieveChi4Int (60 * k + r) = sieveChi4Int r := fun k r ↦ by
    simp only [sieveChi4Int, show (3 ∣ 60 * k + r) ↔ 3 ∣ r by omega,
      show (5 ∣ 60 * k + r) ↔ 5 ∣ r by omega, show (15 ∣ 60 * k + r) ↔ 15 ∣ r by omega,
      show chi4Int (60 * k + r) = chi4Int r by
        rw [show 60 * k + r = 4 * (15 * k) + r by ring, chi4Int_periodic_four]]
  have hlt : ∀ r < 60, sieveChi4Int r = coprimeChi4Int r := by decide
  rw [← Nat.div_add_mod m 60, hs_per, coprimeChi4Int_periodic, hlt _ (Nat.mod_lt m (by decide))]

private noncomputable def coprimeSum (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (coprimeChi4Int m : ℝ) * f (x / (m : ℝ))

private lemma logTwistU_eq_coprimeSum_sub (x : ℝ) :
    logTwistU x = coprimeSum (psiModFour 1) x - coprimeSum (psiModFour 3) x := by
  have hSd : ∀ {d : ℕ}, 0 < d → (chi4Int d : ℝ) * logTwistS (x / (d : ℝ)) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with d ∣ m, (chi4Int m : ℝ) * psiDiff (x / (m : ℝ)) := fun {d} hd ↦ by
    rw [logTwistS_eq_sum_psiDiff, Finset.mul_sum,
      Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← Int.cast_mul, ← chi4Int_mul]]
    exact sum_Ioc_floor_div_eq_filter_dvd hd (fun m ↦ (chi4Int m : ℝ)) psiDiff x
  have h3 : -logTwistS (x / 3) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with 3 ∣ m, (chi4Int m : ℝ) * psiDiff (x / (m : ℝ)) := by
    simpa [show chi4Int 3 = -1 by decide] using hSd (d := 3) (by decide)
  have h5 : logTwistS (x / 5) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with 5 ∣ m, (chi4Int m : ℝ) * psiDiff (x / (m : ℝ)) := by
    simpa [show chi4Int 5 = 1 by decide] using hSd (d := 5) (by decide)
  have h15 : -logTwistS (x / 15) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with 15 ∣ m, (chi4Int m : ℝ) * psiDiff (x / (m : ℝ)) := by
    simpa [show chi4Int 15 = -1 by decide] using hSd (d := 15) (by decide)
  rw [show logTwistU x =
      logTwistS x - (-logTwistS (x / 3)) - logTwistS (x / 5) + (-logTwistS (x / 15)) by
    dsimp only [logTwistU]; ring, logTwistS_eq_sum_psiDiff x, h3, h5, h15,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  dsimp only [coprimeSum, psiDiff]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sieveChi4Int_eq_coprimeChi4Int]
  simp only [sieveChi4Int, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ite,
    Int.cast_zero]; split_ifs <;> ring

private lemma coprimeSum_le {f : ℝ → ℝ} (hf_mono : Monotone f) (hf0 : ∀ t < 1, f t = 0)
    (x : ℝ) : coprimeSum f x ≤ f x := by
  have h := sum_periodic_ge_of_pairs (P := 60) (a := 1) (fun m ↦ -coprimeChi4Int m)
    (fun k r ↦ by simp [coprimeChi4Int_periodic]) hf_mono hf0 x (M := ⌊x⌋₊ + 1) (by omega)
    [(7, 13), (11, 17), (19, 29), (23, 37), (31, 41), (43, 49), (47, 53), (59, 61)]
    (by decide) (by decide)
  rw [show (Finset.Ioc 0 1).filter (fun r ↦ -coprimeChi4Int r ≠ 0) = {1} by decide] at h
  simp only [Finset.sum_singleton, show coprimeChi4Int 1 = 1 by decide, Int.cast_neg, Int.cast_one,
    neg_mul, Finset.sum_neg_distrib, Nat.cast_one, div_one] at h
  dsimp only [coprimeSum]; linarith

private lemma coprimeSum_ge {f : ℝ → ℝ} (hf_mono : Monotone f) (hf0 : ∀ t < 1, f t = 0)
    (x : ℝ) : f x - f (x / 7) - f (x / 11) ≤ coprimeSum f x := by
  have h := sum_periodic_ge_of_pairs (P := 60) (a := 11) coprimeChi4Int coprimeChi4Int_periodic
    hf_mono hf0 x (M := ⌊x⌋₊ + 1) (by omega)
    [(13, 19), (17, 23), (29, 31), (37, 43), (41, 47), (49, 59), (53, 67), (61, 71)]
    (by decide) (by decide)
  rw [show (Finset.Ioc 0 11).filter (fun r ↦ coprimeChi4Int r ≠ 0) = {1, 7, 11} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    or_self, Finset.sum_insert, Finset.sum_singleton, show coprimeChi4Int 1 = 1 by decide,
    show coprimeChi4Int 7 = -1 by decide, show coprimeChi4Int 11 = -1 by decide, Int.cast_one,
    Int.cast_neg, one_mul, neg_one_mul, Nat.cast_one, div_one, Nat.cast_ofNat] at h
  dsimp only [coprimeSum]; linarith

private lemma psiDiff_pair_bounds {y : ℝ} (hy : 1 ≤ y) :
    psiDiff y ≤ psiModFour 1 (y / 7) + psiModFour 1 (y / 11) + 4 * Real.log y ∧
      -psiDiff y ≤ psiModFour 3 (y / 7) + psiModFour 3 (y / 11) + 4 * Real.log y := by
  have hz : ∀ r, ∀ t < 1, psiModFour r t = 0 := fun _ _ ht ↦
    psiModFour_eq_zero_of_lt_two (by linarith)
  have h1_le := coprimeSum_le (psiModFour_mono 1) (hz 1) y
  have h1_ge := coprimeSum_ge (psiModFour_mono 1) (hz 1) y
  have h3_le := coprimeSum_le (psiModFour_mono 3) (hz 3) y
  have h3_ge := coprimeSum_ge (psiModFour_mono 3) (hz 3) y
  obtain ⟨hU_lo, hU_hi⟩ := abs_le.mp (abs_logTwistU_le hy)
  have hU_eq := logTwistU_eq_coprimeSum_sub y
  dsimp only [psiDiff]; exact ⟨by linarith, by linarith⟩

/-- Explicit modulo-$4$ Chebyshev discrepancy bound: for all $y \ge 1$,
`|psiModFour 1 y - psiModFour 3 y| ≤ Chebyshev.psi (y / 7) + Chebyshev.psi (y / 11) + 4 * log y`. -/
theorem abs_psiModFour_one_sub_three_le {y : ℝ} (hy : 1 ≤ y) :
    |psiModFour 1 y - psiModFour 3 y| ≤
      Chebyshev.psi (y / 7) + Chebyshev.psi (y / 11) + 4 * Real.log y := by
  obtain ⟨hpos, hneg⟩ := psiDiff_pair_bounds hy; dsimp only [psiDiff] at hpos hneg
  exact abs_le.mpr
    ⟨by linarith [psiModFour_one_add_three_le (y / 7), psiModFour_nonneg 1 (y / 7),
        psiModFour_one_add_three_le (y / 11), psiModFour_nonneg 1 (y / 11)],
      by linarith [psiModFour_one_add_three_le (y / 7), psiModFour_nonneg 3 (y / 7),
        psiModFour_one_add_three_le (y / 11), psiModFour_nonneg 3 (y / 11)]⟩

private lemma abs_psiDiff_le_iterated {y : ℝ} (hy : 121 ≤ y) :
    |psiDiff y| ≤ (163 / 1000 : ℝ) * y + 53 * Real.log y - 137 := by
  obtain ⟨hpos, hneg⟩ := psiDiff_pair_bounds (by linarith : 1 ≤ y)
  have hmod : ∀ r z, r = 1 ∨ r = 3 → 2 * psiModFour r z ≤ Chebyshev.psi z + |psiDiff z| := by
    intro r z hr; have hsum := psiModFour_one_add_three_le z
    have ha1 := le_abs_self (psiDiff z); have ha2 := neg_le_abs (psiDiff z)
    dsimp only [psiDiff] at ha1 ha2 ⊢; rcases hr with rfl | rfl <;> linarith
  have hD7 := abs_psiModFour_one_sub_three_le (by linarith : 1 ≤ y / 7)
  have hD11 := abs_psiModFour_one_sub_three_le (by linarith : 1 ≤ y / 11)
  change |psiDiff (y / 7)| ≤ _ at hD7; change |psiDiff (y / 11)| ≤ _ at hD11
  rw [div_div, show (7 : ℝ) * 7 = 49 by norm_num, div_div,
    show (7 : ℝ) * 11 = 77 by norm_num] at hD7
  rw [div_div, show (11 : ℝ) * 7 = 77 by norm_num, div_div,
    show (11 : ℝ) * 11 = 121 by norm_num] at hD11
  have hy_pos : 0 < y := by linarith
  have hl7 : Real.log (y / 7) ≤ Real.log y := Real.log_le_log (by positivity) (by linarith)
  have hl11 : Real.log (y / 11) ≤ Real.log y := Real.log_le_log (by positivity) (by linarith)
  have habs_half : |psiDiff y| ≤ (Chebyshev.psi (y / 7) + Chebyshev.psi (y / 49) +
      2 * Chebyshev.psi (y / 77) + Chebyshev.psi (y / 11) + Chebyshev.psi (y / 121) +
        16 * Real.log y) / 2 :=
    abs_le.mpr ⟨by linarith [hmod 3 (y / 7) (Or.inr rfl), hmod 3 (y / 11) (Or.inr rfl)],
      by linarith [hmod 1 (y / 7) (Or.inl rfl), hmod 1 (y / 11) (Or.inl rfl)]⟩
  have hlogs : Real.log (y / 7) + Real.log (y / 49) + 2 * Real.log (y / 77) +
      Real.log (y / 11) + Real.log (y / 121) = 6 * Real.log y - 5 * Real.log 77 := by
    rw [Real.log_div hy_pos.ne' (by norm_num), Real.log_div hy_pos.ne' (by norm_num),
      Real.log_div hy_pos.ne' (by norm_num), Real.log_div hy_pos.ne' (by norm_num),
      Real.log_div hy_pos.ne' (by norm_num),
      show (49 : ℝ) = 7 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (121 : ℝ) = 11 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (77 : ℝ) = 7 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  have hl77 : 6 * Real.log 2 < Real.log 77 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (6 : ℕ) < 77)
  linarith [psi_le_linear_add_log (by linarith : 1 ≤ y / 7),
    psi_le_linear_add_log (by linarith : 1 ≤ y / 49),
    psi_le_linear_add_log (by linarith : 1 ≤ y / 77),
    psi_le_linear_add_log (by linarith : 1 ≤ y / 11),
    psi_le_linear_add_log (by linarith : 1 ≤ y / 121), chebConst_bounds.2.2.1]

/-! ### Closing the Dyadic Increment at `x ≥ 16384` -/

private lemma rpow_inv_le_of_pow_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) {k : ℕ} (hk : k ≠ 0)
    (h : x ≤ b ^ k) : x ^ (k : ℝ)⁻¹ ≤ b := by
  have hpow : (x ^ (k : ℝ)⁻¹) ^ k ≤ b ^ k := by
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk),
      Real.rpow_one]
  exact le_of_not_gt fun hgt ↦ hpow.not_gt (pow_lt_pow_left₀ hgt hb hk)

/-- For every real $x \ge 16384$ and every odd residue class $r$ modulo $4$, the modulo-$4$
Chebyshev function strictly increases across the dyadic half-window $(x / 2, x]$. -/
theorem thetaModFour_half_lt_of_ge {r : ℕ} {x : ℝ} (hx : (16384 : ℝ) ≤ x)
    (hr : r % 4 = 1 ∨ r % 4 = 3) : thetaModFour r (x / 2) < thetaModFour r x := by
  -- Step 1: Compare `thetaModFour r x - thetaModFour r (x / 2)` with `psi` and `psiDiff`.
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpsi_lo : Chebyshev.psi x - Real.log x - |psiDiff x| ≤ 2 * psiModFour r x := by
    have hsum := psiModFour_one_add_three_ge hx1
    have ha1 := le_abs_self (psiDiff x); have ha2 := neg_le_abs (psiDiff x)
    dsimp only [psiDiff] at ha1 ha2 ⊢
    rcases hr with h1 | h3 <;> [rw [← psiModFour_mod r x, h1]; rw [← psiModFour_mod r x, h3]] <;>
      linarith
  have hpsi_hi : 2 * psiModFour r (x / 2) ≤ Chebyshev.psi (x / 2) + |psiDiff (x / 2)| := by
    have hsum := psiModFour_one_add_three_le (x / 2)
    have ha1 := le_abs_self (psiDiff (x / 2)); have ha2 := neg_le_abs (psiDiff (x / 2))
    dsimp only [psiDiff] at ha1 ha2 ⊢
    rcases hr with h1 | h3 <;>
      [rw [← psiModFour_mod r (x / 2), h1]; rw [← psiModFour_mod r (x / 2), h3]] <;> linarith
  have hth_lo : psiModFour r x - (Chebyshev.psi x - Chebyshev.theta x) ≤ thetaModFour r x := by
    linarith [psiModFour_sub_thetaModFour_le r x]
  have hth_hi := thetaModFour_le_psiModFour r (x / 2)
  -- Step 2: Bound the prime-power tail via Costa Pereira's inequality in terms of `u = √x ≥ 128`.
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  let u := Real.sqrt x
  have hu_ge : 128 ≤ u := by
    rw [← (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
      (by norm_num : (128 : ℝ) * 128 = 16384)]; exact Real.sqrt_le_sqrt hx
  have hu_sq : u ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hr2 : x ^ (2 : ℝ)⁻¹ = u := by rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hr3_le : x ^ ((3 : ℕ) : ℝ)⁻¹ ≤ u / 5 :=
    rpow_inv_le_of_pow_le hx_pos.le (by positivity) (by decide)
      (by rw [div_pow, ← hu_sq]; nlinarith)
  have hr5_le : x ^ ((5 : ℕ) : ℝ)⁻¹ ≤ u / 16 :=
    rpow_inv_le_of_pow_le hx_pos.le (by positivity) (by decide)
      (by rw [div_pow, ← hu_sq]; have : 1048576 ≤ u ^ 3 := by nlinarith
          nlinarith)
  norm_num at hr3_le hr5_le
  have hp_r2 := psi_le_linear_add_log (by rw [hr2]; linarith : 1 ≤ x ^ (2 : ℝ)⁻¹)
  have hp_r3 := psi_le_linear_add_log (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 3⁻¹))
  have hp_r5 := psi_le_linear_add_log (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 5⁻¹))
  rw [hr2] at hp_r2 hcp; rw [Real.log_rpow hx_pos] at hp_r3 hp_r5
  have hlog_u : Real.log u = (2 : ℝ)⁻¹ * Real.log x := by rw [← hr2, Real.log_rpow hx_pos]
  -- Step 3: Combine all explicit `ψ` and discrepancy bounds and close the quadratic in `u ≥ 128`.
  have hp_lo := psi_ge_of_one_le hx1
  have hp_half := psi_le_linear_add_log (by linarith : 1 ≤ x / 2)
  have hD_x := abs_psiDiff_le_iterated (by linarith : 121 ≤ x)
  have hD_half := abs_psiDiff_le_iterated (by linarith : 121 ≤ x / 2)
  rw [Real.log_div hx_pos.ne' (by norm_num)] at hp_half hD_half
  obtain ⟨_, _, hl2_lo, hl2_hi⟩ := chebConst_bounds
  have hlog_bound : Real.log x ≤ u / 64 + 8 := by
    have hx_split : x = 16384 * (u / 128) ^ (2 : ℕ) := by rw [div_pow, hu_sq]; ring
    have hlog_ratio := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 128)
    calc
      Real.log x = Real.log 16384 + Real.log ((u / 128) ^ (2 : ℕ)) := by
        conv_lhs => rw [hx_split]; exact Real.log_mul (by norm_num) (by positivity)
      _ = 14 * Real.log 2 + 2 * Real.log (u / 128) := by
        rw [show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num, Real.log_pow, Real.log_pow]; norm_num
      _ ≤ u / 64 + 8 := by linarith
  have hquad_le : (113 / 1000 : ℝ) * x - (285 / 100 : ℝ) * u - 158 * Real.log x + 276 ≤
      2 * (thetaModFour r x - thetaModFour r (x / 2)) := by linarith
  nlinarith [hu_sq, hu_ge, hlog_bound]

end Chebyshev

namespace Nat

/-! ### Erdős's Modulo-4 Bertrand Theorems and Exact Classifications -/

private lemma half_lt_cast_iff_lt_two_mul {n p : ℕ} : (n : ℝ) / 2 < (p : ℝ) ↔ n < 2 * p := by
  rw [div_lt_iff₀ two_pos]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show (n : ℝ) < ((2 * p : ℕ) : ℝ) by push_cast; linarith)
  · have hr : (n : ℝ) < ((2 * p : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr; linarith

private lemma pStep {n r : ℕ} (p : ℕ)
    (H : n < p → ∃ q : ℕ, q.Prime ∧ q % 4 = r ∧ n < 2 * q ∧ q ≤ n)
    (hp : p.Prime := by norm_num) (hmod : p % 4 = r := by rfl) (hn : n < 2 * p := by omega) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = r ∧ n < 2 * q ∧ q ≤ n :=
  if hpn : p ≤ n then ⟨p, hp, hmod, hn, hpn⟩ else H (not_le.mp hpn)

private lemma exists_prime_mod_four_small_iff {B r q : ℕ} (hq : q.Prime) (hq_mod : q % 4 = r)
    (hset : (Finset.Icc 0 B).filter (fun m ↦ m.Prime ∧ m % 4 = r) = {q}) (exc : Finset ℕ)
    (hexc : ∀ n ≤ B, n ∉ exc ↔ q ≤ n ∧ n < 2 * q)
    (hge : ∀ n, B + 1 ≤ n → (∃ p : ℕ, p.Prime ∧ p % 4 = r ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n) ∧
      n ∉ exc) (n : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p % 4 = r ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n) ↔ n ∉ exc := by
  by_cases hB : B + 1 ≤ n
  · exact ⟨fun _ ↦ (hge n hB).2, fun _ ↦ (hge n hB).1⟩
  · rw [hexc n (by omega)]
    refine ⟨?_, fun ⟨hqn, hnq⟩ ↦ ⟨q, hq, hq_mod, half_lt_cast_iff_lt_two_mul.mpr hnq, hqn⟩⟩
    rintro ⟨p, hp, hmod, hgt, hle⟩
    have hmem : p ∈ (Finset.Icc 0 B).filter (fun m ↦ m.Prime ∧ m % 4 = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, by omega⟩, hp, hmod⟩
    rw [hset, Finset.mem_singleton] at hmem; subst hmem
    exact ⟨hle, half_lt_cast_iff_lt_two_mul.mp hgt⟩

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 3`, natural-number form)**: for every `n ≥ 7`,
there exists a prime `p` with `p % 4 = 3`, `n < 2 * p`, and `p ≤ n`. -/
theorem exists_prime_mod_four_eq_three_lt_two_mul {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ n < 2 * p ∧ p ≤ n := by
  by_cases hlarge : 16384 ≤ n
  · obtain ⟨p, hp, hmod, hgt, hle⟩ := Chebyshev.exists_prime_mod_four_in_Ioc_of_thetaModFour_lt
      (by positivity) (Chebyshev.thetaModFour_half_lt_of_ge (r := 3)
        (by exact_mod_cast hlarge : (16384 : ℝ) ≤ n) (Or.inr rfl))
    exact ⟨p, hp, hmod, half_lt_cast_iff_lt_two_mul.mp hgt, Nat.cast_le.mp hle⟩
  · refine pStep 12979 fun h ↦ pStep 6491 fun h ↦ pStep 3251 fun h ↦ pStep 1627 fun h ↦ ?_
    refine pStep 827 fun h ↦ pStep 419 fun h ↦ pStep 211 fun h ↦ pStep 107 fun h ↦ ?_
    refine pStep 59 fun h ↦ pStep 31 fun h ↦ pStep 19 fun h ↦ pStep 11 fun h ↦ ?_
    exact pStep 7 fun h ↦ absurd h (by omega)

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 3`, half-window form)**: for every `n ≥ 7`,
there exists a prime `p` with `p % 4 = 3` and `(n : ℝ) / 2 < p ≤ n`. -/
theorem exists_prime_mod_four_eq_three_in_half_window {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n := by
  obtain ⟨p, hp, hmod, hgt, hle⟩ := exists_prime_mod_four_eq_three_lt_two_mul hn
  exact ⟨p, hp, hmod, half_lt_cast_iff_lt_two_mul.mpr hgt, hle⟩

/-- Exact classification of all natural numbers `n` whose half-window `(n / 2, n]` contains a
prime `p ≡ 3 (mod 4)`: such a prime exists if and only if `n ∉ {0, 1, 2, 6}`. -/
theorem exists_prime_mod_four_eq_three_in_half_window_iff (n : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n) ↔
      n ∉ ({0, 1, 2, 6} : Finset ℕ) :=
  exists_prime_mod_four_small_iff (B := 6) (r := 3) (q := 3) (by norm_num) rfl (by decide)
    {0, 1, 2, 6} (by decide) (fun m hm ↦ ⟨exists_prime_mod_four_eq_three_in_half_window hm, by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩) n

/-- Sharpness counterexample at `n = 6`: the half-window `(3, 6]` contains no prime congruent to
`3` modulo `4` (its only prime is `5 ≡ 1 (mod 4)`). -/
theorem not_exists_prime_mod_four_eq_three_in_half_window_six :
    ¬∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (6 : ℝ) / 2 < (p : ℝ) ∧ p ≤ 6 := by
  intro h; rw [← Nat.cast_ofNat (n := 6), exists_prime_mod_four_eq_three_in_half_window_iff] at h
  exact h (by decide)

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 1`, natural-number form)**: for every `n ≥ 13`,
there exists a prime `p` with `p % 4 = 1`, `n < 2 * p`, and `p ≤ n`. -/
theorem exists_prime_mod_four_eq_one_lt_two_mul {n : ℕ} (hn : 13 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < 2 * p ∧ p ≤ n := by
  by_cases hlarge : 16384 ≤ n
  · obtain ⟨p, hp, hmod, hgt, hle⟩ := Chebyshev.exists_prime_mod_four_in_Ioc_of_thetaModFour_lt
      (by positivity) (Chebyshev.thetaModFour_half_lt_of_ge (r := 1)
        (by exact_mod_cast hlarge : (16384 : ℝ) ≤ n) (Or.inl rfl))
    exact ⟨p, hp, hmod, half_lt_cast_iff_lt_two_mul.mp hgt, Nat.cast_le.mp hle⟩
  · refine pStep 11789 fun h ↦ pStep 5897 fun h ↦ pStep 2969 fun h ↦ pStep 1493 fun h ↦ ?_
    refine pStep 773 fun h ↦ pStep 389 fun h ↦ pStep 197 fun h ↦ pStep 101 fun h ↦ ?_
    refine pStep 53 fun h ↦ pStep 29 fun h ↦ pStep 17 fun h ↦ pStep 13 fun h ↦ absurd h (by omega)

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 1`, half-window form)**: for every `n ≥ 13`,
there exists a prime `p` with `p % 4 = 1` and `(n : ℝ) / 2 < p ≤ n`. -/
theorem exists_prime_mod_four_eq_one_in_half_window {n : ℕ} (hn : 13 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n := by
  obtain ⟨p, hp, hmod, hgt, hle⟩ := exists_prime_mod_four_eq_one_lt_two_mul hn
  exact ⟨p, hp, hmod, half_lt_cast_iff_lt_two_mul.mpr hgt, hle⟩

/-- Exact classification of all natural numbers `n` whose half-window `(n / 2, n]` contains a
prime `p ≡ 1 (mod 4)`: such a prime exists if and only if
`n ∉ {0, 1, 2, 3, 4, 10, 11, 12}`. -/
theorem exists_prime_mod_four_eq_one_in_half_window_iff (n : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n) ↔
      n ∉ ({0, 1, 2, 3, 4, 10, 11, 12} : Finset ℕ) :=
  exists_prime_mod_four_small_iff (B := 12) (r := 1) (q := 5) (by norm_num) rfl (by decide)
    {0, 1, 2, 3, 4, 10, 11, 12} (by decide)
    (fun m hm ↦ ⟨exists_prime_mod_four_eq_one_in_half_window hm, by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩) n

/-- Sharpness counterexample at `n = 12`: the half-window `(6, 12]` contains no prime congruent to
`1` modulo `4` (its primes are `7` and `11`, both congruent to `3` modulo `4`). -/
theorem not_exists_prime_mod_four_eq_one_in_half_window_twelve :
    ¬∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (12 : ℝ) / 2 < (p : ℝ) ∧ p ≤ 12 := by
  intro h; rw [← Nat.cast_ofNat (n := 12), exists_prime_mod_four_eq_one_in_half_window_iff] at h
  exact h (by decide)

end Nat
