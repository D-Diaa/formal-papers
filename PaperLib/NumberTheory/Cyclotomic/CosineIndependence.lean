/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.RootsOfUnity.Complex
import PaperLib.NumberTheory.Cyclotomic.MannDescent

/-!
# Denominator Characterization and Berger's Cosine Independence Theorem

This module develops two connected tools in cyclotomic and trigonometric number theory,
building on Mann's $p$-descent (`PaperLib.NumberTheory.Cyclotomic.MannDescent`). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Rational denominator characterization and root-of-unity bridge**:
   `Rat.den_eq_sInf_mul_int` characterizes `r.den` as the least positive integer $q$ such that
   $r q \in \mathbb{Z}$, and `Complex.exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff` proves that
   $\exp(r \pi i)^{2n} = 1 \iff r.\mathrm{den} \mid n$, specializing to characterizations of
   $\exp(r \pi i) = \pm 1$, $\exp(r \pi i)^2 = \pm 1$, $\exp(r \pi i)^6 = 1$, and
   $\exp(r \pi i)^{10} = 1$, alongside the rational and pentic cosine relations for
   $r.\mathrm{den} \le 3$ and $r.\mathrm{den} = 5$.

2. **Berger's theorem (2018) on rational independence of cosines**:
   For $r_1, r_2 \in \mathbb{Q}$ with $r_1 - r_2 \notin \mathbb{Z}$ and
   $r_1 + r_2 \notin \mathbb{Z}$, `Real.linearIndependent_one_cos_rat_mul_pi_iff` proves that
   $1, \cos(r_1 \pi), \cos(r_2 \pi)$ are $\mathbb{Q}$-linearly independent if and only if
   $r_1.\mathrm{den} \ge 4$, $r_2.\mathrm{den} \ge 4$, and
   $\neg (r_1.\mathrm{den} = 5 \land r_2.\mathrm{den} = 5)$. Concrete independence and sharpness
   witnesses illustrate every boundary condition.

## Main results

- `Rat.den_dvd_iff_exists_mul_int`, `Rat.exists_intCast_iff_den_eq_one`,
  `Rat.den_eq_sInf_mul_int`: denominator characterizations for rational numbers.
- `Complex.exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff` and its specializations at exponents
  `2`, `4`, `6`, `10`: root-of-unity order bridge for `exp (r * π * I)`.
- `Real.exists_rat_cos_rat_mul_pi_of_den_le_three`,
  `Real.cos_rat_mul_pi_mem_span_cos_two_pi_div_five`: rational and pentic cosine identities.
- `Real.linearIndependent_one_cos_rat_mul_pi`,
  `Real.eq_zero_of_add_mul_cos_rat_mul_pi_eq_zero`,
  `Real.linearIndependent_one_cos_rat_mul_pi_iff`,
  `Real.linearIndependent_fin3_one_cos_rat_mul_pi_iff`: Berger's criterion for $\mathbb{Q}$-linear
  independence of $1, \cos(r_1 \pi), \cos(r_2 \pi)$.
- `Real.linearIndependent_one_cos_pi_div_four_cos_pi_div_six` and the four negative boundary
  theorems: concrete independence and sharpness witnesses.

## References

- D. H. Lehmer, *A Note on Trigonometric Algebraic Numbers*, Amer. Math. Monthly **40** (1933),
  `doi:10.2307/2301023`.
- H. B. Mann, *On linear relations between roots of unity*, Mathematika **12** (1965),
  `doi:10.1112/s0025579300005210`.
- J. H. Conway and A. J. Jones, *Trigonometric diophantine equations (On vanishing sums of roots of
  unity)*, Acta Arith. **30** (1976), `doi:10.4064/aa-30-3-229-240`.
- S. Lang, *Cyclotomic Fields*, Springer, 1978, `doi:10.1007/978-1-4612-9945-5`.
- L. C. Washington, *Introduction to Cyclotomic Fields*, Springer, 1997,
  `doi:10.1007/978-1-4612-1934-7`.
- A. Berger, *On linear independence of trigonometric numbers*, 2018.

## Tags

cyclotomic, roots of unity, Mann's theorem, Niven's theorem, Berger's theorem, cosine independence
-/

public section

section RatDenominatorAndRoots

namespace Rat

/-- A rational number `r` has integer multiple `r * n` iff `r.den ∣ n`. -/
theorem den_dvd_iff_exists_mul_int (r : ℚ) (n : ℕ) : r.den ∣ n ↔ ∃ z : ℤ, r * n = z := by
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨r.num * k, ?_⟩
    nth_rw 1 [← r.num_div_den]; push_cast; field_simp [hden]
  · rintro ⟨z, hz⟩
    have hq : (r.num : ℚ) * (n : ℚ) = (z : ℚ) * (r.den : ℚ) := by
      rw [← hz]; nth_rw 2 [← r.num_div_den]; field_simp [hden]
    have hint : r.num * (n : ℤ) = z * (r.den : ℤ) := by exact_mod_cast hq
    have hcop : IsCoprime (r.den : ℤ) r.num :=
      Int.isCoprime_iff_nat_coprime.mpr r.reduced.symm
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left ⟨z, by linarith⟩)

/-- A rational number `r` is an integer iff `r.den = 1`. -/
theorem exists_intCast_iff_den_eq_one (r : ℚ) : (∃ z : ℤ, r = z) ↔ r.den = 1 := by
  simpa [Nat.dvd_one] using (den_dvd_iff_exists_mul_int r 1).symm

/-- `r.den` is the least positive natural number `q` for which `r * q` is an integer. -/
theorem den_eq_sInf_mul_int (r : ℚ) :
    r.den = sInf {q : ℕ | 0 < q ∧ ∃ z : ℤ, r * q = z} := by
  symm
  refine le_antisymm
    (Nat.sInf_le ⟨r.den_pos, (den_dvd_iff_exists_mul_int r r.den).mp dvd_rfl⟩)
    (le_csInf ⟨r.den, r.den_pos, (den_dvd_iff_exists_mul_int r r.den).mp dvd_rfl⟩ ?_)
  rintro q ⟨hqpos, hz⟩
  exact Nat.le_of_dvd hqpos ((den_dvd_iff_exists_mul_int r q).mpr hz)

end Rat

namespace Complex

/-- For any rational `r` and natural number `n`, `exp(r * π * I) ^ (2 * n) = 1 ↔ r.den ∣ n`. -/
theorem exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff (r : ℚ) (n : ℕ) :
    Complex.exp (r * Real.pi * Complex.I) ^ (2 * n) = 1 ↔ r.den ∣ n := by
  rw [pow_mul, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((r : ℂ) * Real.pi * Complex.I) =
    2 * Real.pi * Complex.I * (r : ℂ) by push_cast; ring]
  exact (Complex.isPrimitiveRoot_exp_rat r).pow_eq_one_iff_dvd n

/-- `exp(r * π * I)` equals `1` or `-1` iff `r.den = 1`. -/
theorem exp_rat_mul_pi_mul_I_eq_one_or_neg_one_iff (r : ℚ) :
    Complex.exp (r * Real.pi * Complex.I) = 1 ∨
      Complex.exp (r * Real.pi * Complex.I) = -1 ↔ r.den = 1 := by
  rw [← sq_eq_one_iff]
  simpa using exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff r 1

/-- `exp(r * π * I) ^ 2` equals `1` or `-1` iff `r.den ∣ 2`. -/
theorem exp_rat_mul_pi_mul_I_sq_eq_one_or_neg_one_iff (r : ℚ) :
    Complex.exp (r * Real.pi * Complex.I) ^ 2 = 1 ∨
      Complex.exp (r * Real.pi * Complex.I) ^ 2 = -1 ↔ r.den ∣ 2 := by
  rw [← sq_eq_one_iff, ← pow_mul]
  simpa using exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff r 2

/-- `exp(r * π * I) ^ 6 = 1 ↔ r.den ∣ 3`. -/
theorem exp_rat_mul_pi_mul_I_pow_six_eq_one_iff (r : ℚ) :
    Complex.exp (r * Real.pi * Complex.I) ^ 6 = 1 ↔ r.den ∣ 3 := by
  simpa using exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff r 3

/-- `exp(r * π * I) ^ 10 = 1 ↔ r.den ∣ 5`. -/
theorem exp_rat_mul_pi_mul_I_pow_ten_eq_one_iff (r : ℚ) :
    Complex.exp (r * Real.pi * Complex.I) ^ 10 = 1 ↔ r.den ∣ 5 := by
  simpa using exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff r 5

end Complex

namespace Real

private lemma cos_rat_mul_pi_eq_negOnePow_mul_fract (r : ℚ) :
    Real.cos (r * Real.pi) =
      (-1 : ℝ) ^ ⌊r⌋ * Real.cos (((Int.fract r : ℚ) : ℝ) * Real.pi) := by
  have hcast : (r : ℝ) = ((⌊r⌋ : ℤ) : ℝ) + ((Int.fract r : ℚ) : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_add, Int.floor_add_fract]
  conv_lhs => rw [hcast]
  rw [add_mul, Real.cos_add, Real.cos_int_mul_pi, Real.sin_int_mul_pi, zero_mul, sub_zero,
    mul_comm]

private lemma intCast_zpow_neg_one_eq (k : ℤ) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ (-1 : ℝ) ^ k = (s : ℝ) := by
  rcases Int.even_or_odd k with hk | hk
  · exact ⟨1, Or.inl rfl, by rw [hk.neg_one_zpow, Rat.cast_one]⟩
  · exact ⟨-1, Or.inr rfl, by rw [hk.neg_one_zpow, Rat.cast_neg, Rat.cast_one]⟩

private lemma fract_num_nonneg_lt_den (r : ℚ) :
    0 ≤ (Int.fract r).num ∧ (Int.fract r).num < ((Int.fract r).den : ℤ) := by
  let f := Int.fract r
  have hden_pos : (0 : ℚ) < (f.den : ℚ) := Nat.cast_pos.mpr f.den_pos
  have hf_eq : (f.num : ℚ) = f * (f.den : ℚ) := by
    have h := f.num_div_den; field_simp [hden_pos.ne'] at h ⊢; exact h
  exact ⟨by exact_mod_cast (hf_eq ▸ mul_nonneg (Int.fract_nonneg r) hden_pos.le),
    by exact_mod_cast (hf_eq ▸ (mul_lt_iff_lt_one_left hden_pos).mpr (Int.fract_lt_one r))⟩

private lemma fract_cases_of_den_le_three {f : ℚ} (h0 : 0 ≤ f.num) (hlt : f.num < f.den)
    (hle : f.den ≤ 3) : f = 0 ∨ f = 1 / 2 ∨ f = 1 / 3 ∨ f = 2 / 3 := by
  have hdp := f.den_pos; have hred := f.reduced
  have : f.den = 1 ∨ f.den = 2 ∨ f.den = 3 := by omega
  rcases this with hd | hd | hd <;> rw [hd] at hlt hred
  · have hn : f.num = 0 := by omega
    left; rw [← f.num_div_den, hn]; simp
  · rcases (by omega : f.num = 0 ∨ f.num = 1) with h0 | h1
    · rw [h0] at hred; norm_num at hred
    · right; left; rw [← f.num_div_den, h1, hd]; norm_num
  · rcases (by omega : f.num = 0 ∨ f.num = 1 ∨ f.num = 2) with h0 | h1 | h2
    · rw [h0] at hred; norm_num at hred
    · right; right; left; rw [← f.num_div_den, h1, hd]; norm_num
    · right; right; right; rw [← f.num_div_den, h2, hd]; norm_num

/-- Whenever `r.den ≤ 3`, `cos(r * π)` is rational. -/
theorem exists_rat_cos_rat_mul_pi_of_den_le_three {r : ℚ} (hr : r.den ≤ 3) :
    ∃ q : ℚ, Real.cos (r * Real.pi) = q := by
  obtain ⟨h0, hlt⟩ := fract_num_nonneg_lt_den r
  obtain ⟨s, _, hs⟩ := intCast_zpow_neg_one_eq ⌊r⌋
  have hcases := fract_cases_of_den_le_three h0 hlt ((Rat.den_intFract r).symm ▸ hr)
  have hf_rat : ∃ q₀ : ℚ, Real.cos (((Int.fract r : ℚ) : ℝ) * Real.pi) = q₀ := by
    rcases hcases with h | h | h | h <;> rw [h]
    · exact ⟨1, by simp⟩
    · exact ⟨0, by push_cast; rw [one_div, inv_mul_eq_div, Real.cos_pi_div_two]⟩
    · exact ⟨1 / 2, by push_cast; rw [one_div, inv_mul_eq_div, Real.cos_pi_div_three]⟩
    · exact ⟨-1 / 2, by
        rw [show ((2 / 3 : ℚ) : ℝ) * Real.pi = Real.pi - Real.pi / 3 by push_cast; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num⟩
  obtain ⟨q₀, hq₀⟩ := hf_rat
  exact ⟨s * q₀, by rw [cos_rat_mul_pi_eq_negOnePow_mul_fract, hs, hq₀]; push_cast; rfl⟩

private lemma cos_two_pi_div_five_add_cos_four_pi_div_five :
    Real.cos (2 * Real.pi / 5) + Real.cos (4 * Real.pi / 5) = -1 / 2 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hω : IsPrimitiveRoot ω 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  have hsum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 :=
    (mul_eq_zero.mp (by linear_combination hω.pow_eq_one :
      (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0)).resolve_left
      (sub_ne_zero.mpr (hω.ne_one (by decide)))
  have hre : (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4).re = 0 := by rw [hsum]; simp
  have hpow_re (k : ℕ) : (ω ^ k).re = Real.cos (k * (2 * Real.pi / 5)) := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    rw [show (k : ℂ) * (2 * Real.pi * Complex.I / 5) =
      ((k * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  have h1 : ω.re = Real.cos (2 * Real.pi / 5) := by simpa using hpow_re 1
  have h2 : (ω ^ 2).re = Real.cos (4 * Real.pi / 5) := by rw [hpow_re 2]; ring_nf
  have h3 : (ω ^ 3).re = Real.cos (4 * Real.pi / 5) := by
    rw [hpow_re 3, show ((3 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 by
      push_cast; ring, Real.cos_two_pi_sub]
  have h4 : (ω ^ 4).re = Real.cos (2 * Real.pi / 5) := by
    rw [hpow_re 4, show ((4 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 by
      push_cast; ring, Real.cos_two_pi_sub]
  simp only [Complex.add_re, Complex.one_re] at hre
  linarith

/-- Whenever `r.den = 5`, `cos(r * π)` lies in the `ℚ`-span of `1` and `cos(2 * π / 5)` with a
nonzero coefficient on `cos(2 * π / 5)`. -/
theorem cos_rat_mul_pi_mem_span_cos_two_pi_div_five {r : ℚ} (hr : r.den = 5) :
    ∃ a b : ℚ, b ≠ 0 ∧ Real.cos (r * Real.pi) = a + b * Real.cos (2 * Real.pi / 5) := by
  let f := Int.fract r
  have hf_den : f.den = 5 := (Rat.den_intFract r).trans hr
  obtain ⟨h0, hlt⟩ := fract_num_nonneg_lt_den r
  change 0 ≤ f.num at h0; change f.num < (f.den : ℤ) at hlt
  have hred := f.reduced; rw [hf_den] at hred
  obtain ⟨s, hs_pm, hs⟩ := intCast_zpow_neg_one_eq ⌊r⌋
  have hs_ne : s ≠ 0 := by rcases hs_pm with rfl | rfl <;> norm_num
  have h45 := cos_two_pi_div_five_add_cos_four_pi_div_five
  have hf_span : ∃ a₀ b₀ : ℚ, b₀ ≠ 0 ∧
      Real.cos ((f : ℝ) * Real.pi) = a₀ + b₀ * Real.cos (2 * Real.pi / 5) := by
    rcases (by omega : f.num = 0 ∨ f.num = 1 ∨ f.num = 2 ∨ f.num = 3 ∨ f.num = 4) with
      h0' | h1 | h2 | h3 | h4
    · rw [h0'] at hred; norm_num at hred
    · refine ⟨1 / 2, 1, one_ne_zero, ?_⟩
      rw [show f = 1 / 5 by rw [← f.num_div_den, h1, hf_den]; norm_num,
        show ((1 / 5 : ℚ) : ℝ) * Real.pi = Real.pi - 4 * Real.pi / 5 by push_cast; ring,
        Real.cos_pi_sub]
      push_cast; linarith
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [show f = 2 / 5 by rw [← f.num_div_den, h2, hf_den]; norm_num]
      push_cast; ring_nf
    · refine ⟨0, -1, by norm_num, ?_⟩
      rw [show f = 3 / 5 by rw [← f.num_div_den, h3, hf_den]; norm_num,
        show ((3 / 5 : ℚ) : ℝ) * Real.pi = Real.pi - 2 * Real.pi / 5 by push_cast; ring,
        Real.cos_pi_sub]
      push_cast; ring
    · refine ⟨-1 / 2, -1, by norm_num, ?_⟩
      rw [show f = 4 / 5 by rw [← f.num_div_den, h4, hf_den]; norm_num]
      rw [show ((4 / 5 : ℚ) : ℝ) * Real.pi = 4 * Real.pi / 5 by push_cast; ring]
      push_cast; linarith
  obtain ⟨a₀, b₀, hb₀, hf_eq⟩ := hf_span
  exact ⟨s * a₀, s * b₀, mul_ne_zero hs_ne hb₀, by
    rw [cos_rat_mul_pi_eq_negOnePow_mul_fract, hs]; change (s : ℝ) * Real.cos ((f : ℝ) * _) = _
    rw [hf_eq]; push_cast; ring⟩

end Real

end RatDenominatorAndRoots

section BergerTheorem

namespace Real

private lemma exp_rat_pow_two_mul_ne_one {r : ℚ} {n : ℕ} (hn : 0 < n) (hden : n < r.den) :
    Complex.exp (r * Real.pi * Complex.I) ^ (2 * n) ≠ 1 := fun h ↦
  not_le.mpr hden
    (Nat.le_of_dvd hn ((Complex.exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff r n).mp h))

private lemma exp_rat_mul_ne_pm1 {r : ℚ} (hr : ¬ ∃ z : ℤ, r = z) :
    Complex.exp (r * Real.pi * Complex.I) ≠ 1 ∧
      Complex.exp (r * Real.pi * Complex.I) ≠ -1 := by
  rw [ne_eq, ne_eq, ← not_or, Complex.exp_rat_mul_pi_mul_I_eq_one_or_neg_one_iff,
    ← Rat.exists_intCast_iff_den_eq_one]
  exact hr

private lemma exp_rat_pairs_distinct {r₁ r₂ : ℚ} (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den)
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z)
    (ζ₁ ζ₂ : ℂ) (hζ₁ : ζ₁ = Complex.exp (r₁ * Real.pi * Complex.I))
    (hζ₂ : ζ₂ = Complex.exp (r₂ * Real.pi * Complex.I)) :
    ζ₁ ≠ 1 ∧ ζ₁ ≠ -1 ∧ ζ₂ ≠ 1 ∧ ζ₂ ≠ -1 ∧
    ζ₁ ≠ ζ₁⁻¹ ∧ ζ₁ ≠ -ζ₁⁻¹ ∧ ζ₂ ≠ ζ₂⁻¹ ∧ ζ₂ ≠ -ζ₂⁻¹ ∧
    ζ₁ ≠ ζ₂ ∧ ζ₁ ≠ -ζ₂ ∧ ζ₁ ≠ ζ₂⁻¹ ∧ ζ₁ ≠ -ζ₂⁻¹ := by
  subst hζ₁; subst hζ₂
  have hz1 : Complex.exp (r₁ * Real.pi * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hz2 : Complex.exp (r₂ * Real.pi * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hp2 {r : ℚ} (hr : 4 ≤ r.den) : Complex.exp (r * Real.pi * Complex.I) ^ 2 ≠ 1 :=
    exp_rat_pow_two_mul_ne_one (n := 1) one_pos (by omega)
  have hp4 {r : ℚ} (hr : 4 ≤ r.den) : Complex.exp (r * Real.pi * Complex.I) ^ 4 ≠ 1 :=
    exp_rat_pow_two_mul_ne_one (n := 2) two_pos (by omega)
  have hpm {r : ℚ} (hr : 4 ≤ r.den) :
      Complex.exp (r * Real.pi * Complex.I) ≠ 1 ∧
        Complex.exp (r * Real.pi * Complex.I) ≠ -1 := by
    rw [ne_eq, ne_eq, ← not_or, ← sq_eq_one_iff]; exact hp2 hr
  have hinv_pair {u : ℂ} (hu0 : u ≠ 0) (hu2 : u ^ 2 ≠ 1) (hu4 : u ^ 4 ≠ 1) :
      u ≠ u⁻¹ ∧ u ≠ -u⁻¹ :=
    ⟨fun h ↦ hu2 (by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel₀ hu0),
     fun h ↦ hu4 (by
       have hsq : u ^ 2 = -1 := by rw [sq]; nth_rw 2 [h]; rw [mul_neg, mul_inv_cancel₀ hu0]
       rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]; norm_num)⟩
  have hsub_pm := exp_rat_mul_ne_pm1 hsub
  have hmul_sub : Complex.exp (r₁ * Real.pi * Complex.I) *
      (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹ =
      Complex.exp (((r₁ - r₂ : ℚ) : ℂ) * Real.pi * Complex.I) := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hmul_sub] at hsub_pm
  have hadd_pm := exp_rat_mul_ne_pm1 hadd
  have hmul_add : Complex.exp (r₁ * Real.pi * Complex.I) *
      Complex.exp (r₂ * Real.pi * Complex.I) =
      Complex.exp (((r₁ + r₂ : ℚ) : ℂ) * Real.pi * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hmul_add] at hadd_pm
  have hpm1 := hpm hr₁; have hpm2 := hpm hr₂
  have hi1 := hinv_pair hz1 (hp2 hr₁) (hp4 hr₁); have hi2 := hinv_pair hz2 (hp2 hr₂) (hp4 hr₂)
  exact ⟨hpm1.1, hpm1.2, hpm2.1, hpm2.2, hi1.1, hi1.2, hi2.1, hi2.2,
    fun h ↦ hsub_pm.1 (by rw [h, mul_inv_cancel₀ hz2]),
    fun h ↦ hsub_pm.2 (by rw [h, neg_mul, mul_inv_cancel₀ hz2]),
    fun h ↦ hadd_pm.1 (by rw [h, inv_mul_cancel₀ hz2]),
    fun h ↦ hadd_pm.2 (by rw [h, neg_mul, inv_mul_cancel₀ hz2])⟩

private lemma five_set_ne_neg {u v : ℂ} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu_n1 : u ≠ -1) (hv_n1 : v ≠ -1) (hu_in : u ≠ -u⁻¹) (hv_in : v ≠ -v⁻¹)
    (huv_n : u ≠ -v) (huv_in : u ≠ -v⁻¹) :
    ∀ x ∈ ({1, u, u⁻¹, v, v⁻¹} : Finset ℂ),
      ∀ y ∈ ({1, u, u⁻¹, v, v⁻¹} : Finset ℂ), x ≠ -y := by
  have hsym : ∀ {a b : ℂ}, a ≠ -b → b ≠ -a := fun h hba ↦ h (by linear_combination hba)
  have hinv : ∀ {a b : ℂ}, a ≠ -b → a⁻¹ ≠ -b⁻¹ := fun h hab ↦
    h (by simpa using congrArg Inv.inv hab)
  have hu_n1' : u⁻¹ ≠ -1 := fun h ↦ hu_n1 (by simpa using congrArg Inv.inv h)
  have hv_n1' : v⁻¹ ≠ -1 := fun h ↦ hv_n1 (by simpa using congrArg Inv.inv h)
  have hui_nv : u⁻¹ ≠ -v := fun h ↦ huv_in (by simpa using congrArg Inv.inv h)
  have h_diag : ∀ z : ℂ, z ≠ 0 → z ≠ -z := fun z hz h ↦
    hz ((mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left (by norm_num))
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (norm_num; done)
    | exact h_diag _ (by simp [hu0, hv0])
    | exact hu_n1 | exact hsym hu_n1 | exact hu_n1' | exact hsym hu_n1'
    | exact hv_n1 | exact hsym hv_n1 | exact hv_n1' | exact hsym hv_n1'
    | exact hu_in | exact hsym hu_in | exact hv_in | exact hsym hv_in
    | exact huv_n | exact hsym huv_n | exact hinv huv_n | exact hsym (hinv huv_n)
    | exact huv_in | exact hsym huv_in | exact hui_nv | exact hsym hui_nv

private lemma isRootOfUnity_exp_rat (r : ℚ) :
    ∃ n : ℕ, 0 < n ∧ Complex.exp (r * Real.pi * Complex.I) ^ n = 1 :=
  ⟨2 * r.den, Nat.mul_pos two_pos r.den_pos,
    (Complex.exp_rat_mul_pi_mul_I_pow_two_mul_eq_one_iff r r.den).mpr dvd_rfl⟩

private lemma two_mul_cos_rat_mul_pi_eq_exp_add_inv (r : ℚ) :
    (2 : ℂ) * (Real.cos (r * Real.pi) : ℂ) =
      Complex.exp (r * Real.pi * Complex.I) + (Complex.exp (r * Real.pi * Complex.I))⁻¹ := by
  have h1 : Complex.exp (r * Real.pi * Complex.I) =
      (Real.cos (r * Real.pi) : ℂ) + (Real.sin (r * Real.pi) : ℂ) * Complex.I := by
    rw [show (r : ℂ) * Real.pi * Complex.I = ((r * Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : (Complex.exp (r * Real.pi * Complex.I))⁻¹ =
      (Real.cos (r * Real.pi) : ℂ) - (Real.sin (r * Real.pi) : ℂ) * Complex.I := by
    rw [← Complex.exp_neg,
      show -((r : ℂ) * Real.pi * Complex.I) = ((-(r * Real.pi) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h2, h1]; ring

private lemma not_pair_and_third_sixth_roots {u w : ℂ} (hu0 : u ≠ 0)
    (hu4 : u ^ 4 ≠ 1) (hu6 : u ^ 6 ≠ 1) (hw4 : w ^ 4 ≠ 1)
    (h_ne : u ≠ w ∧ u ≠ -w ∧ u⁻¹ ≠ w ∧ u⁻¹ ≠ -w)
    (hT6 : ∀ z ∈ ({u, u⁻¹, w} : Finset ℂ), (z * u⁻¹) ^ 6 = 1) : False := by
  -- Step 1: Set `x = u⁻²` and `y = w u⁻¹`; both are sixth roots of unity.
  let x : ℂ := (u ^ 2)⁻¹
  let y : ℂ := w * u⁻¹
  have hx6 : x ^ 6 = 1 := by
    have hu_inv := hT6 u⁻¹ (Finset.mem_insert_of_mem (Finset.mem_insert_self u⁻¹ {w}))
    rwa [show u⁻¹ * u⁻¹ = x by dsimp [x]; rw [sq, mul_inv]] at hu_inv
  have hy6 : y ^ 6 = 1 :=
    hT6 w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
  -- Step 2: Deduce `x² - x + 1 = 0` and `y⁴ + y² + 1 = 0` from `u⁴, u⁶ ≠ 1` and `w ≠ ±u`.
  have hx_n1 : x ≠ -1 := fun h ↦ hu4 (by
    have hsq : u ^ 2 = -1 := by simpa [x] using congrArg Inv.inv h
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]; norm_num)
  have hx3 : x ^ 3 = -1 := by
    rcases mul_eq_zero.mp (by linear_combination hx6 : (x ^ 3 - 1) * (x ^ 3 + 1) = 0) with h1 | h1
    · exfalso; apply hu6
      have h6i : (u ^ 6)⁻¹ = 1 := by
        have hx3_eq : x ^ 3 = 1 := sub_eq_zero.mp h1
        simpa [x, ← pow_mul] using hx3_eq
      exact inv_eq_one.mp h6i
    · exact eq_neg_of_add_eq_zero_left h1
  have hx2 : x ^ 2 - x + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hx3 : (x + 1) * (x ^ 2 - x + 1) = 0)).resolve_left
      (fun h ↦ hx_n1 (eq_neg_of_add_eq_zero_left h))
  have hy1 : y ≠ 1 := fun h ↦ h_ne.1 (by
    calc u = y * u := by rw [h, one_mul]
      _ = w := by dsimp [y]; rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one])
  have hy_n1 : y ≠ -1 := fun h ↦ h_ne.2.1 (by
    calc u = -(y * u) := by rw [h]; ring
      _ = -w := by dsimp [y]; rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one])
  have hy4 : y ^ 4 + y ^ 2 + 1 = 0 := by
    rcases mul_eq_zero.mp
      (by linear_combination hy6 : (y - 1) * (y + 1) * (y ^ 4 + y ^ 2 + 1) = 0) with h12 | hq
    · exact (mul_eq_zero.mp h12).elim (fun h1 ↦ absurd (sub_eq_zero.mp h1) hy1)
        (fun h2 ↦ absurd (eq_neg_of_add_eq_zero_left h2) hy_n1)
    · exact hq
  -- Step 3: Factor `(y² - x²)(y² + x) = 0`, contradicting either `u⁻¹ ≠ ±w` or `w⁴ ≠ 1`.
  rcases mul_eq_zero.mp
    (by linear_combination hy4 - y ^ 2 * hx2 - hx3 : (y ^ 2 - x ^ 2) * (y ^ 2 + x) = 0) with
    hyx2 | hynx
  · rcases mul_eq_zero.mp (by linear_combination hyx2 : (y - x) * (y + x) = 0) with hs | ha
    · refine h_ne.2.2.1 ?_
      calc u⁻¹ = x * u := by dsimp [x]; rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
        _ = y * u := by rw [sub_eq_zero.mp hs]
        _ = w := by dsimp [y]; rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
    · refine h_ne.2.2.2 ?_
      calc u⁻¹ = x * u := by dsimp [x]; rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
        _ = -(y * u) := by rw [eq_neg_of_add_eq_zero_right ha]; ring
        _ = -w := by dsimp [y]; rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
  · have hw2 : w ^ 2 = -1 := by
      have hwu : w = y * u := by dsimp [y]; rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
      calc w ^ 2 = y ^ 2 * u ^ 2 := by rw [hwu, mul_pow]
        _ = -x * u ^ 2 := by rw [eq_neg_of_add_eq_zero_left hynx]
        _ = -((u ^ 2)⁻¹ * u ^ 2) := by dsimp [x]; ring
        _ = -1 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hu0)]
    exact hw4 (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hw2]; norm_num)

private lemma not_pair_sub_third_sixth_roots {r₁ r₂ : ℚ} (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den)
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z) {T : Finset ℂ}
    (hT : Complex.IsMinimalRootSum T) (hT3 : T.card = 3)
    (hT_sub : T ⊆ {Complex.exp (r₁ * Real.pi * Complex.I),
        (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹,
        Complex.exp (r₂ * Real.pi * Complex.I),
        (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹})
    (h_pair : {Complex.exp (r₁ * Real.pi * Complex.I),
        (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹} ⊆ T) : False := by
  let ζ₁ : ℂ := Complex.exp (r₁ * Real.pi * Complex.I)
  let ζ₂ : ℂ := Complex.exp (r₂ * Real.pi * Complex.I)
  have hζ₁_ne0 : ζ₁ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨_, _, _, _, _, _, _, _, h12_sub, h12_nsub, h12_add, h12_nadd⟩ :=
    exp_rat_pairs_distinct hr₁ hr₂ hsub hadd ζ₁ ζ₂ rfl rfl
  have h12_isub : ζ₁⁻¹ ≠ ζ₂⁻¹ := fun h ↦ h12_sub (inv_inj.mp h)
  have h12_insub : ζ₁⁻¹ ≠ -ζ₂⁻¹ := fun h ↦ h12_nsub (by simpa using congrArg Inv.inv h)
  have h12_iadd : ζ₁⁻¹ ≠ ζ₂ := fun h ↦ h12_add (by simpa using congrArg Inv.inv h)
  have h12_inadd : ζ₁⁻¹ ≠ -ζ₂ := fun h ↦ h12_nadd (by simpa using congrArg Inv.inv h)
  have h1_mem : ζ₁ ∈ T := h_pair (Finset.mem_insert_self _ _)
  have h1i_mem : ζ₁⁻¹ ∈ T := h_pair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hT' : Complex.IsMinimalRootSum (T.image (· * ζ₁⁻¹)) :=
    hT.image_mul_inv (isRootOfUnity_exp_rat r₁)
  have h1'_mem : (1 : ℂ) ∈ T.image (· * ζ₁⁻¹) :=
    Finset.mem_image.mpr ⟨ζ₁, h1_mem, mul_inv_cancel₀ hζ₁_ne0⟩
  have hcard' : (T.image (· * ζ₁⁻¹)).card = 3 := by
    rw [Finset.card_image_of_injective T (fun x y hxy ↦
      mul_right_cancel₀ (inv_ne_zero hζ₁_ne0) hxy), hT3]
  have h6_rot : ∀ z ∈ T, (z * ζ₁⁻¹) ^ 6 = 1 := fun z hz ↦
    hT'.pow_six_eq_one_of_card_eq_three h1'_mem hcard' (Finset.mem_image_of_mem _ hz)
  have hex_w : ∃ w ∈ T, w = ζ₂ ∨ w = ζ₂⁻¹ := by
    by_contra hno; push Not at hno
    have hsub1' : T ⊆ {ζ₁, ζ₁⁻¹} := fun z hz ↦ by
      rcases (by simpa [Finset.mem_insert, Finset.mem_singleton] using hT_sub hz :
        z = ζ₁ ∨ z = ζ₁⁻¹ ∨ z = ζ₂ ∨ z = ζ₂⁻¹) with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd rfl (hno _ hz).1
      · exact absurd rfl (hno _ hz).2
    have hle2 : T.card ≤ 2 := (Finset.card_le_card hsub1').trans Finset.card_le_two
    omega
  have hp1_4 := exp_rat_pow_two_mul_ne_one (r := r₁) (n := 2) two_pos (by omega)
  have hp1_6 := exp_rat_pow_two_mul_ne_one (r := r₁) (n := 3) (by decide) (by omega)
  have hp2_4 := exp_rat_pow_two_mul_ne_one (r := r₂) (n := 2) two_pos (by omega)
  obtain ⟨w, hwT, rfl | rfl⟩ := hex_w
  · refine not_pair_and_third_sixth_roots hζ₁_ne0 hp1_4 hp1_6 hp2_4
      ⟨h12_sub, h12_nsub, h12_iadd, h12_inadd⟩ fun z hz ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h6_rot _ h1_mem
    · exact h6_rot _ h1i_mem
    · exact h6_rot _ hwT
  · refine not_pair_and_third_sixth_roots hζ₁_ne0 hp1_4 hp1_6
      (fun h ↦ hp2_4 (by rwa [inv_pow, inv_eq_one] at h))
      ⟨h12_add, h12_nadd, h12_isub, h12_insub⟩ fun z hz ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h6_rot _ h1_mem
    · exact h6_rot _ h1i_mem
    · exact h6_rot _ hwT

private lemma rat_eq_false_of_add_mul_cos_eq_zero (r : ℚ) (hr : 3 < r.den) {a b : ℚ}
    (hb : b ≠ 0) (h : (a : ℝ) + (b : ℝ) * Real.cos (r * Real.pi) = 0) : False :=
  (irrational_cos_rat_mul_pi hr).ne_rat (-a / b)
    (by push_cast; exact eq_div_of_mul_eq (Rat.cast_ne_zero.mpr hb) (by linear_combination h))

private lemma card_inter_pair_le_one {T : Finset ℂ} {u : ℂ} (hne : u ≠ u⁻¹)
    (hnsub : ¬ ({u, u⁻¹} ⊆ T)) : (T ∩ {u, u⁻¹}).card ≤ 1 := by
  by_contra hgt
  have hpair : ({u, u⁻¹} : Finset ℂ).card = 2 := Finset.card_pair hne
  have heq : T ∩ {u, u⁻¹} = {u, u⁻¹} :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hnsub (heq ▸ Finset.inter_subset_left)

private lemma not_minimalRootSum_card_three_of_one_mem {r₁ r₂ : ℚ}
    (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den) {T : Finset ℂ}
    (hT : Complex.IsMinimalRootSum T) (hT3 : T.card = 3) (h1T : (1 : ℂ) ∈ T)
    (hTS : T ⊆ {1, Complex.exp (r₁ * Real.pi * Complex.I),
      (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹,
      Complex.exp (r₂ * Real.pi * Complex.I),
      (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹}) : False := by
  have h6 (z : ℂ) (hz : z ∈ T) : z ^ 6 = 1 :=
    hT.pow_six_eq_one_of_card_eq_three h1T hT3 hz
  obtain ⟨z, hz_er⟩ : (T.erase 1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h1T, hT3]; decide
  have hzT : z ∈ T := Finset.erase_subset 1 T hz_er
  have hzne1 : z ≠ 1 := (Finset.mem_erase.mp hz_er).1
  have hzS := hTS hzT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
  have h6_den {r : ℚ} (hr : 4 ≤ r.den)
      (h : Complex.exp (r * Real.pi * Complex.I) ^ 6 = 1) : False := by
    have hle : r.den ≤ 3 := Nat.le_of_dvd (by decide)
      ((Complex.exp_rat_mul_pi_mul_I_pow_six_eq_one_iff r).mp h)
    omega
  rcases hzS with rfl | rfl | rfl | rfl | rfl
  · exact hzne1 rfl
  · exact h6_den hr₁ (h6 _ hzT)
  · exact h6_den hr₁ (by have hinv := h6 _ hzT; rwa [inv_pow, inv_eq_one] at hinv)
  · exact h6_den hr₂ (h6 _ hzT)
  · exact h6_den hr₂ (by have hinv := h6 _ hzT; rwa [inv_pow, inv_eq_one] at hinv)

private lemma not_minimalRootSum_card_three_of_one_notMem {r₁ r₂ : ℚ}
    (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den)
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z)
    (h1_ne_inv : Complex.exp (r₁ * Real.pi * Complex.I) ≠
      (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹)
    (h2_ne_inv : Complex.exp (r₂ * Real.pi * Complex.I) ≠
      (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹)
    {T : Finset ℂ} (hT : Complex.IsMinimalRootSum T) (hT3 : T.card = 3) (h1T : (1 : ℂ) ∉ T)
    (hTS : T ⊆ {1, Complex.exp (r₁ * Real.pi * Complex.I),
      (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹,
      Complex.exp (r₂ * Real.pi * Complex.I),
      (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹}) : False := by
  let ζ₁ : ℂ := Complex.exp (r₁ * Real.pi * Complex.I)
  let ζ₂ : ℂ := Complex.exp (r₂ * Real.pi * Complex.I)
  have hTS₀ : T ⊆ {ζ₁, ζ₁⁻¹, ζ₂, ζ₂⁻¹} := fun z hz ↦ by
    have hzS := hTS hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | hmem
    · exact absurd hz h1T
    · simp [ζ₁, ζ₂, hmem]
  have hpair_cases : ({ζ₁, ζ₁⁻¹} ⊆ T) ∨ ({ζ₂, ζ₂⁻¹} ⊆ T) := by
    by_contra hnone; push Not at hnone
    have h1_le : (T ∩ {ζ₁, ζ₁⁻¹}).card ≤ 1 := card_inter_pair_le_one h1_ne_inv hnone.1
    have h2_le : (T ∩ {ζ₂, ζ₂⁻¹}).card ≤ 1 := card_inter_pair_le_one h2_ne_inv hnone.2
    have hcov : T = (T ∩ {ζ₁, ζ₁⁻¹}) ∪ (T ∩ {ζ₂, ζ₂⁻¹}) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with ⟨hz, _⟩ | ⟨hz, _⟩ <;> exact hz⟩
      rcases (by simpa [Finset.mem_insert, Finset.mem_singleton] using hTS₀ hz :
        z = ζ₁ ∨ z = ζ₁⁻¹ ∨ z = ζ₂ ∨ z = ζ₂⁻¹) with rfl | rfl | rfl | rfl <;> simp [hz]
    have hle2 : T.card ≤ 2 := hcov ▸ (Finset.card_union_le _ _).trans (by omega)
    omega
  rcases hpair_cases with hsub1 | hsub2
  · exact not_pair_sub_third_sixth_roots hr₁ hr₂ hsub hadd hT hT3 hTS₀ hsub1
  · have hsub' : ¬ ∃ z : ℤ, r₂ - r₁ = z := by
      rintro ⟨z, hz⟩; exact hsub ⟨-z, by push_cast; linarith⟩
    have hadd' : ¬ ∃ z : ℤ, r₂ + r₁ = z := by
      rintro ⟨z, hz⟩; exact hadd ⟨z, by linarith⟩
    have hTS₀' : T ⊆ {ζ₂, ζ₂⁻¹, ζ₁, ζ₁⁻¹} := fun z hz ↦ by
      have hmem := hTS₀ hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl <;> simp
    exact not_pair_sub_third_sixth_roots hr₂ hr₁ hsub' hadd' hT hT3 hTS₀' hsub2

private lemma not_minimalRootSum_card_five {r₁ r₂ : ℚ}
    (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den) (h5 : ¬ (r₁.den = 5 ∧ r₂.den = 5))
    {T : Finset ℂ} (hT : Complex.IsMinimalRootSum T) (hT5 : T.card = 5)
    (hT_no_neg : ∀ x ∈ T, ∀ y ∈ T, x ≠ -y)
    (hTS : T ⊆ {1, Complex.exp (r₁ * Real.pi * Complex.I),
      (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹,
      Complex.exp (r₂ * Real.pi * Complex.I),
      (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹})
    (hS_card : ({1, Complex.exp (r₁ * Real.pi * Complex.I),
      (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹,
      Complex.exp (r₂ * Real.pi * Complex.I),
      (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹} : Finset ℂ).card = 5) : False := by
  have hTS_eq : T = {1, Complex.exp (r₁ * Real.pi * Complex.I),
      (Complex.exp (r₁ * Real.pi * Complex.I))⁻¹,
      Complex.exp (r₂ * Real.pi * Complex.I),
      (Complex.exp (r₂ * Real.pi * Complex.I))⁻¹} :=
    Finset.eq_of_subset_of_card_le hTS (by omega)
  have h1T : (1 : ℂ) ∈ T := by simp [hTS_eq]
  have h10 (z : ℂ) (hz : z ∈ T) : z ^ 10 = 1 :=
    hT.pow_ten_eq_one_of_card_eq_five_of_forall_ne_neg h1T hT5 hT_no_neg hz
  have hd1 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
    ((Complex.exp_rat_mul_pi_mul_I_pow_ten_eq_one_iff r₁).mp (h10 _ (by simp [hTS_eq])))
  have hd2 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
    ((Complex.exp_rat_mul_pi_mul_I_pow_ten_eq_one_iff r₂).mp (h10 _ (by simp [hTS_eq])))
  exact h5 ⟨by omega, by omega⟩

private lemma eq_zero_of_add_mul_cos_rat_mul_pi_eq_zero_aux {r₁ r₂ : ℚ}
    (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den) (h5 : ¬ (r₁.den = 5 ∧ r₂.den = 5))
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z)
    {a b c : ℚ}
    (heq : (a : ℝ) + (b : ℝ) * Real.cos (r₁ * Real.pi) + (c : ℝ) * Real.cos (r₂ * Real.pi) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  -- Step 1: Discharge degenerate cases (`b = 0` or `c = 0`) via Niven's theorem.
  by_cases hb0 : b = 0
  · by_cases hc0 : c = 0
    · rw [hb0, hc0] at heq; simp only [Rat.cast_zero, zero_mul, add_zero] at heq
      exact ⟨Rat.cast_eq_zero.mp heq, hb0, hc0⟩
    · exact False.elim (rat_eq_false_of_add_mul_cos_eq_zero r₂ (by omega) hc0
        (by rw [hb0, Rat.cast_zero, zero_mul, add_zero] at heq; exact heq))
  · by_cases hc0 : c = 0
    · exact False.elim (rat_eq_false_of_add_mul_cos_eq_zero r₁ (by omega) hb0
        (by rw [hc0, Rat.cast_zero, zero_mul, add_zero] at heq; exact heq))
    · -- Step 2: Rewrite the relation on the 5-element negation-free root set `S`.
      exfalso
      let ζ₁ : ℂ := Complex.exp (r₁ * Real.pi * Complex.I)
      let ζ₂ : ℂ := Complex.exp (r₂ * Real.pi * Complex.I)
      have hζ₁_ne0 : ζ₁ ≠ 0 := Complex.exp_ne_zero _
      have hζ₂_ne0 : ζ₂ ≠ 0 := Complex.exp_ne_zero _
      obtain ⟨h1_ne1, h1_nen1, h2_ne1, h2_nen1, h1_ne_inv, h1_ne_ninv, h2_ne_inv, h2_ne_ninv,
        h12_sub, h12_nsub, h12_add, h12_nadd⟩ :=
        exp_rat_pairs_distinct hr₁ hr₂ hsub hadd ζ₁ ζ₂ rfl rfl
      have h1i_ne_1 : ζ₁⁻¹ ≠ 1 := fun h ↦ h1_ne1 (inv_eq_one.mp h)
      have h2i_ne_1 : ζ₂⁻¹ ≠ 1 := fun h ↦ h2_ne1 (inv_eq_one.mp h)
      have h12_isub : ζ₁⁻¹ ≠ ζ₂⁻¹ := fun h ↦ h12_sub (inv_inj.mp h)
      have h12_iadd : ζ₁⁻¹ ≠ ζ₂ := fun h ↦ h12_add (by simpa using congrArg Inv.inv h)
      have hsum_c : (2 * a : ℂ) * 1 + (b : ℂ) * ζ₁ + (b : ℂ) * ζ₁⁻¹ +
          (c : ℂ) * ζ₂ + (c : ℂ) * ζ₂⁻¹ = 0 := by
        have hc := congrArg (fun x : ℝ ↦ (2 : ℂ) * (x : ℂ)) heq
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast,
          Complex.ofReal_zero, mul_zero] at hc
        calc (2 * a : ℂ) * 1 + (b : ℂ) * ζ₁ + (b : ℂ) * ζ₁⁻¹ + (c : ℂ) * ζ₂ + (c : ℂ) * ζ₂⁻¹
            = (2 : ℂ) * (a : ℂ) + (b : ℂ) * ((2 : ℂ) * Real.cos (r₁ * Real.pi)) +
                (c : ℂ) * ((2 : ℂ) * Real.cos (r₂ * Real.pi)) := by
                  rw [two_mul_cos_rat_mul_pi_eq_exp_add_inv r₁,
                    two_mul_cos_rat_mul_pi_eq_exp_add_inv r₂]
                  ring
          _ = 0 := by linear_combination hc
      let S : Finset ℂ := {1, ζ₁, ζ₁⁻¹, ζ₂, ζ₂⁻¹}
      have hS_card : S.card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair h2_ne_inv] <;>
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        · exact ⟨h12_iadd, h12_isub⟩
        · exact ⟨h1_ne_inv, h12_sub, h12_add⟩
        · exact ⟨h1_ne1.symm, h1i_ne_1.symm, h2_ne1.symm, h2i_ne_1.symm⟩
      have hS_no_neg : ∀ x ∈ S, ∀ y ∈ S, x ≠ -y :=
        five_set_ne_neg hζ₁_ne0 hζ₂_ne0 h1_nen1 h2_nen1 h1_ne_ninv h2_ne_ninv h12_nsub h12_nadd
      let coeff : ℂ → ℚ := fun z ↦
        (if z = 1 then 2 * a else 0) + (if z = ζ₁ then b else 0) + (if z = ζ₁⁻¹ then b else 0) +
          (if z = ζ₂ then c else 0) + (if z = ζ₂⁻¹ then c else 0)
      have sum_ind {w : ℂ} (hw : w ∈ S) (q : ℚ) :
          ∑ z ∈ S, ((if z = w then q else 0 : ℚ) : ℂ) * z = (q : ℂ) * w := by
        rw [Finset.sum_eq_single w]
        · simp
        · intro z _ hzw; simp [hzw]
        · exact fun h ↦ absurd hw h
      have hcoeff_sum : ∑ z ∈ S, (coeff z : ℂ) * z = 0 := by
        simp only [coeff, Rat.cast_add, add_mul, Finset.sum_add_distrib]
        rw [sum_ind (by simp [S]) (2 * a), sum_ind (by simp [S]) b,
          sum_ind (by simp [S]) b, sum_ind (by simp [S]) c, sum_ind (by simp [S]) c]
        push_cast; exact hsum_c
      have hS_roots : ∀ z ∈ S, ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := fun z hz ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, one_pos, one_pow 1⟩
        · exact isRootOfUnity_exp_rat r₁
        · obtain ⟨n, hn, hpow⟩ := isRootOfUnity_exp_rat r₁
          exact ⟨n, hn, by rw [inv_pow, hpow, inv_one]⟩
        · exact isRootOfUnity_exp_rat r₂
        · obtain ⟨n, hn, hpow⟩ := isRootOfUnity_exp_rat r₂
          exact ⟨n, hn, by rw [inv_pow, hpow, inv_one]⟩
      have hc_nontriv : ∃ z ∈ S, coeff z ≠ 0 := ⟨ζ₁, by simp [S], by
        dsimp [coeff]
        rw [ite_eq_right h1_ne1, ite_eq_left rfl, ite_eq_right h1_ne_inv,
          ite_eq_right h12_sub, ite_eq_right h12_add]
        simpa using hb0⟩
      -- Step 3: Extract a minimal root sum `T ⊆ S`; negation-freeness forces `#T ∈ {3, 5}`.
      obtain ⟨T, hTS, hT⟩ := Complex.exists_isMinimalRootSum_subset hS_roots hc_nontriv hcoeff_sum
      have hT_no_neg : ∀ x ∈ T, ∀ y ∈ T, x ≠ -y := fun x hx y hy ↦ hS_no_neg x (hTS hx) y (hTS hy)
      have hT_le : T.card ≤ 5 := hS_card ▸ Finset.card_le_card hTS
      have hT_cases : T.card = 3 ∨ T.card = 5 := by
        have hne1 := hT.card_ne_one
        have hne2 := hT.card_ne_two_of_forall_ne_neg hT_no_neg
        have hne4 := hT.card_ne_four_of_forall_ne_neg hT_no_neg
        have hpos := Finset.card_pos.mpr hT.nonempty
        omega
      -- Step 4: Eliminate `#T = 3` (split by `1 ∈ T`) and `#T = 5` via Mann's descent bounds.
      rcases hT_cases with hT3 | hT5
      · by_cases h1T : (1 : ℂ) ∈ T
        · exact not_minimalRootSum_card_three_of_one_mem hr₁ hr₂ hT hT3 h1T hTS
        · exact not_minimalRootSum_card_three_of_one_notMem hr₁ hr₂ hsub hadd
            h1_ne_inv h2_ne_inv hT hT3 h1T hTS
      · exact not_minimalRootSum_card_five hr₁ hr₂ h5 hT hT5 hT_no_neg hTS hS_card

/-- **Berger's theorem (sufficient direction)**: if `r₁ - r₂ ∉ ℤ`, `r₁ + r₂ ∉ ℤ`, `4 ≤ r₁.den`,
`4 ≤ r₂.den`, and `¬ (r₁.den = 5 ∧ r₂.den = 5)`, then `1, cos(r₁ π), cos(r₂ π)` are `ℚ`-linearly
independent. -/
theorem linearIndependent_one_cos_rat_mul_pi {r₁ r₂ : ℚ}
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z)
    (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den) (h5 : ¬ (r₁.den = 5 ∧ r₂.den = 5)) :
    LinearIndependent ℚ ![1, Real.cos (r₁ * Real.pi), Real.cos (r₂ * Real.pi)] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
    mul_one] at hg
  have ⟨h0, h1, h2⟩ := eq_zero_of_add_mul_cos_rat_mul_pi_eq_zero_aux hr₁ hr₂ h5 hsub hadd hg
  intro i; fin_cases i <;> assumption

/-- Scalar-equation form of Berger's theorem: under the hypotheses of Berger's theorem, any
vanishing `ℚ`-linear combination `a + b * cos(r₁ π) + c * cos(r₂ π) = 0` has `a = b = c = 0`. -/
theorem eq_zero_of_add_mul_cos_rat_mul_pi_eq_zero {r₁ r₂ : ℚ}
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z)
    (hr₁ : 4 ≤ r₁.den) (hr₂ : 4 ≤ r₂.den) (h5 : ¬ (r₁.den = 5 ∧ r₂.den = 5))
    {a b c : ℚ}
    (heq : (a : ℝ) + (b : ℝ) * Real.cos (r₁ * Real.pi) + (c : ℝ) * Real.cos (r₂ * Real.pi) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  eq_zero_of_add_mul_cos_rat_mul_pi_eq_zero_aux hr₁ hr₂ h5 hsub hadd heq

/-- **Berger's theorem (2018)**: for rational numbers `r₁, r₂` with `r₁ - r₂ ∉ ℤ` and
`r₁ + r₂ ∉ ℤ`, the real numbers `1, cos(r₁ π), cos(r₂ π)` are `ℚ`-linearly independent if and
only if `4 ≤ r₁.den`, `4 ≤ r₂.den`, and `¬ (r₁.den = 5 ∧ r₂.den = 5)`. -/
theorem linearIndependent_one_cos_rat_mul_pi_iff (r₁ r₂ : ℚ)
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z) :
    LinearIndependent ℚ ![1, Real.cos (r₁ * Real.pi), Real.cos (r₂ * Real.pi)] ↔
      4 ≤ r₁.den ∧ 4 ≤ r₂.den ∧ ¬ (r₁.den = 5 ∧ r₂.den = 5) := by
  constructor
  · intro hlin; rw [Fintype.linearIndependent_iff] at hlin
    have h4₁ : 4 ≤ r₁.den := by
      by_contra hlt
      obtain ⟨q, hq⟩ := exists_rat_cos_rat_mul_pi_of_den_le_three (by omega : r₁.den ≤ 3)
      have h1 := hlin ![-q, 1, 0] (by rw [Fin.sum_univ_three]; simp [Rat.smul_def, hq]) 1
      norm_num at h1
    have h4₂ : 4 ≤ r₂.den := by
      by_contra hlt
      obtain ⟨q, hq⟩ := exists_rat_cos_rat_mul_pi_of_den_le_three (by omega : r₂.den ≤ 3)
      have h2 := hlin ![-q, 0, 1] (by rw [Fin.sum_univ_three]; simp [Rat.smul_def, hq]) 2
      norm_num at h2
    have h5 : ¬ (r₁.den = 5 ∧ r₂.den = 5) := by
      rintro ⟨hd1, hd2⟩
      obtain ⟨a₁, b₁, _, hc1⟩ := cos_rat_mul_pi_mem_span_cos_two_pi_div_five hd1
      obtain ⟨a₂, b₂, hb₂, hc2⟩ := cos_rat_mul_pi_mem_span_cos_two_pi_div_five hd2
      have hsum : ∑ i : Fin 3, (![b₁ * a₂ - b₂ * a₁, b₂, -b₁] : Fin 3 → ℚ) i •
          ![1, Real.cos (r₁ * Real.pi), Real.cos (r₂ * Real.pi)] i = 0 := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
          mul_one, hc1, hc2]
        push_cast; ring
      exact hb₂ (hlin _ hsum 1)
    exact ⟨h4₁, h4₂, h5⟩
  · rintro ⟨hr₁, hr₂, h5⟩; exact linearIndependent_one_cos_rat_mul_pi hsub hadd hr₁ hr₂ h5

/-- Function-indexed `Fin 3 → ℝ` version of `Real.linearIndependent_one_cos_rat_mul_pi_iff`. -/
theorem linearIndependent_fin3_one_cos_rat_mul_pi_iff (r₁ r₂ : ℚ)
    (hsub : ¬ ∃ z : ℤ, r₁ - r₂ = z) (hadd : ¬ ∃ z : ℤ, r₁ + r₂ = z) :
    LinearIndependent ℚ (fun i : Fin 3 ↦
      if i = 0 then (1 : ℝ) else if i = 1 then Real.cos (r₁ * Real.pi)
      else Real.cos (r₂ * Real.pi)) ↔
      4 ≤ r₁.den ∧ 4 ≤ r₂.den ∧ ¬ (r₁.den = 5 ∧ r₂.den = 5) := by
  have heq : (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else if i = 1 then Real.cos (r₁ * Real.pi)
      else Real.cos (r₂ * Real.pi)) = ![1, Real.cos (r₁ * Real.pi), Real.cos (r₂ * Real.pi)] := by
    ext i; fin_cases i <;> rfl
  rw [heq]; exact linearIndependent_one_cos_rat_mul_pi_iff r₁ r₂ hsub hadd

private lemma not_linearIndependent_of_cos_eq_neg {r₁ r₂ : ℚ}
    (hcos : Real.cos (r₂ * Real.pi) = -Real.cos (r₁ * Real.pi)) :
    ¬ LinearIndependent ℚ ![1, Real.cos (r₁ * Real.pi), Real.cos (r₂ * Real.pi)] := by
  intro hlin; rw [Fintype.linearIndependent_iff] at hlin
  have hsum : ∑ i : Fin 3, (![0, 1, 1] : Fin 3 → ℚ) i •
      ![1, Real.cos (r₁ * Real.pi), Real.cos (r₂ * Real.pi)] i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
      Rat.cast_zero, zero_mul, Rat.cast_one, one_mul, zero_add]
    rw [hcos]; ring
  have h1 := hlin (![0, 1, 1] : Fin 3 → ℚ) hsum 1; norm_num at h1

/-- Active positive witness: `1, cos(π/4), cos(π/6)` are `ℚ`-linearly independent. -/
theorem linearIndependent_one_cos_pi_div_four_cos_pi_div_six :
    LinearIndependent ℚ ![1, Real.cos ((1 / 4 : ℚ) * Real.pi),
      Real.cos ((1 / 6 : ℚ) * Real.pi)] := by
  refine (linearIndependent_one_cos_rat_mul_pi_iff (1 / 4) (1 / 6) ?_ ?_).mpr (by norm_num) <;>
  · rw [Rat.exists_intCast_iff_den_eq_one]; norm_num

/-- Sharpness witness for `¬ (r₁.den = 5 ∧ r₂.den = 5)`: at `(2/5, 4/5)`, both denominators are
`5 ≥ 4` and `r₁ ± r₂ ∉ ℤ`, yet `1 + 2 cos(2π/5) + 2 cos(4π/5) = 0`. -/
theorem not_linearIndependent_one_cos_two_pi_div_five_cos_four_pi_div_five :
    ¬ LinearIndependent ℚ ![1, Real.cos ((2 / 5 : ℚ) * Real.pi),
      Real.cos ((4 / 5 : ℚ) * Real.pi)] := by
  rw [linearIndependent_one_cos_rat_mul_pi_iff (2 / 5) (4 / 5)
    (by rw [Rat.exists_intCast_iff_den_eq_one]; norm_num)
    (by rw [Rat.exists_intCast_iff_den_eq_one]; norm_num)]; norm_num

/-- Sharpness witness for `4 ≤ r₁.den`: at `(1/3, 1/4)`, `1, cos(π/3), cos(π/4)` are linearly
dependent because `cos(π/3) = 1/2`. -/
theorem not_linearIndependent_one_cos_pi_div_three_cos_pi_div_four :
    ¬ LinearIndependent ℚ ![1, Real.cos ((1 / 3 : ℚ) * Real.pi),
      Real.cos ((1 / 4 : ℚ) * Real.pi)] := by
  rw [linearIndependent_one_cos_rat_mul_pi_iff (1 / 3) (1 / 4)
    (by rw [Rat.exists_intCast_iff_den_eq_one]; norm_num)
    (by rw [Rat.exists_intCast_iff_den_eq_one]; norm_num)]; norm_num

/-- Sharpness witness for `r₁ + r₂ ∉ ℤ`: at `(1/4, 3/4)`, both denominators are `4`, yet
`cos(π/4) + cos(3π/4) = 0`. -/
theorem not_linearIndependent_one_cos_pi_div_four_cos_three_pi_div_four :
    (∃ z : ℤ, (1 / 4 : ℚ) + 3 / 4 = z) ∧
    ¬ LinearIndependent ℚ ![1, Real.cos ((1 / 4 : ℚ) * Real.pi),
      Real.cos ((3 / 4 : ℚ) * Real.pi)] :=
  ⟨⟨1, by norm_num⟩, not_linearIndependent_of_cos_eq_neg (by
    rw [show ((3 / 4 : ℚ) : ℝ) * Real.pi = Real.pi - ((1 / 4 : ℚ) : ℝ) * Real.pi by
      push_cast; ring, Real.cos_pi_sub])⟩

/-- Sharpness witness for `r₁ - r₂ ∉ ℤ`: at `(1/4, 5/4)`, both denominators are `4`, yet
`cos(π/4) + cos(5π/4) = 0`. -/
theorem not_linearIndependent_one_cos_pi_div_four_cos_five_pi_div_four :
    (∃ z : ℤ, (1 / 4 : ℚ) - 5 / 4 = z) ∧
    ¬ LinearIndependent ℚ ![1, Real.cos ((1 / 4 : ℚ) * Real.pi),
      Real.cos ((5 / 4 : ℚ) * Real.pi)] :=
  ⟨⟨-1, by norm_num⟩, not_linearIndependent_of_cos_eq_neg (by
    rw [show ((5 / 4 : ℚ) : ℝ) * Real.pi = ((1 / 4 : ℚ) : ℝ) * Real.pi + Real.pi by
      push_cast; ring, Real.cos_add_pi])⟩

end Real

end BergerTheorem
