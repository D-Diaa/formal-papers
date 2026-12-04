/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.BorelRegulatorVolume.RegulatorLatticeRank
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.Regulator

import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Riemann–Hurwitz Zeta Special Values, Commensurable Covolumes, and Class Number Residues

In *Values of zeta-functions, étale cohomology, and algebraic $K$-theory* (Lecture Notes in Math.,
vol. 342, Springer, 1973, 489–501) and A. Borel's *Cohomologie de $\mathrm{SL}_n$ et valeurs de
fonctions zeta aux points entiers* (Ann. Sci. École Norm. Sup. (4) **10** (1977), 215–240, §12),
special values of zeta functions at negative integers $1 - i$ are governed by Bernoulli parity,
commensurability invariance of rational covolume ratios, and Dedekind's analytic class number
residue at $s = 0$:
1. **Exact analytic parity of complex `riemannZeta` across all negative integers**:
   for every $i \ge 2$, $\zeta(1 - i) = -B_i / i$. For every $m \ge 1$, odd Bernoulli vanishing
   $B_{2m+1} = 0$ forces trivial zeros $\zeta(-2m) = 0$ (matching
   $\dim_{\mathbb{R}} \mathbb{Q}_\infty^+ = 1$), whereas Euler's series formula
   $\sum_{n=1}^\infty n^{-2m} = (-1)^{m+1} 2^{2m-1} \pi^{2m} B_{2m} / (2m)! > 0$ proves
   $(-1)^{m+1} B_{2m} > 0$ and strict nonvanishing $\zeta(1 - 2m) \ne 0$ with alternating sign
   $(-1)^m \zeta(1 - 2m) > 0$ (matching $\dim_{\mathbb{R}} \mathbb{Q}_\infty^- = 0$), alongside
   Euler's rational $\pi^{2m}$-period identity at $s = 2m$.
2. **Cyclotomic Bernoulli denominators $w_{2m}(\mathbb{Q})$**:
   for every $m \ge 1$, the reduced denominator $w_{2m}(\mathbb{Q}) = \mathrm{den}(B_{2m} / (4m))$
   satisfies $w_{2m}(\mathbb{Q}) \cdot |\zeta(1 - 2m)| = 2 |\mathrm{num}(B_{2m} / (4m))| \in
   2\mathbb{Z}_{>0}$, taking exact values $w_2(\mathbb{Q}) = 24$, $w_4(\mathbb{Q}) = 240$, and
   $w_6(\mathbb{Q}) = 504$ with $w_{2m}(\mathbb{Q}) |\zeta(1 - 2m)| = 2$ for $m \in \{1, 2, 3\}$.
3. **$\mathrm{GL}_r(\mathbb{Q})$-commensurability invariance of rational period-covolume ratios**:
   when two full-rank lattices $B_1, B_2$ in $\mathbb{R}^r$ share a finite-index sublattice
   $M_1 \cdot B_1 = M_2 \cdot B_2$ ($\det M_1, \det M_2 \ne 0$), rationality of
   $(z / D) / \mathrm{covol}(B)$ in $\mathbb{Q}^\times$ is preserved under passage from $B_1$ to
   $B_2$, scaling by $|\det M_2| / |\det M_1| \in \mathbb{Q}_{>0}$.
4. **Canonical Dedekind analytic class number residue at $s = 0$**:
   constructed directly from Mathlib's `NumberField.classNumber F`, `NumberField.Units.regulator F`,
   and `NumberField.Units.torsionOrder F` ($w_F = |\mu(F)|$, even and $\ge 2$ for every number
   field, equal to $2$ whenever $r_1(F) \ge 1$), `-h_F R_F / w_F < 0` is strictly negative for every
   number field $F$ and evaluates over $\mathbb{Q}$ ($h_{\mathbb{Q}} = 1, R_{\mathbb{Q}} = 1,
   w_{\mathbb{Q}} = 2$) to `-1/2 = riemannZeta 0`.

## References

* S. Lichtenbaum, *Values of zeta-functions, étale cohomology, and algebraic $K$-theory*, Lecture
  Notes in Math., vol. 342, Springer, 1973, 489–501.
* A. Borel, *Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zeta aux points entiers*, Ann.
  Sci. École Norm. Sup. (4) **10** (1977), 215–240, §12.
* L. C. Washington, *Introduction to Cyclotomic Fields*, GTM 83, 2nd ed., Springer, 1997, Ch. 4–5.
-/

public section
noncomputable section

open scoped BigOperators
open NumberField
open PaperLib.NumberTheory.Iwasawa.BorelRegulatorVolume.RegulatorLatticeRank

namespace PaperLib.NumberTheory.Iwasawa.BorelRegulatorVolume.LichtenbaumZetaResidue

/-! ### 1. Bernoulli Parity and Analytic Zeros vs Nonvanishing of `riemannZeta` -/

/-- Exact value $B_3 = 0$ derived from Mathlib's `sum_bernoulli` recurrence
(`\label{thm:brv-lzr-bernoulli}`). -/
theorem bernoulli_three_eq_zero : bernoulli 3 = 0 := by
  have h := sum_bernoulli 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two] at h
  norm_num [Nat.choose] at h
  linarith

/-- Exact value $B_4 = -1/30$ derived from Mathlib's `sum_bernoulli` recurrence
(`\label{thm:brv-lzr-bernoulli}`). -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero] at h
  norm_num [Nat.choose] at h
  linarith

/-- Exact value $B_5 = 0$ derived from Mathlib's `sum_bernoulli` recurrence
(`\label{thm:brv-lzr-bernoulli}`). -/
theorem bernoulli_five_eq_zero : bernoulli 5 = 0 := by
  have h := sum_bernoulli 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero,
    bernoulli_four_eq] at h
  norm_num [Nat.choose] at h
  linarith

/-- Exact value $B_6 = 1/42$ derived from Mathlib's `sum_bernoulli` recurrence
(`\label{thm:brv-lzr-bernoulli}`). -/
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq_zero,
    bernoulli_four_eq, bernoulli_five_eq_zero] at h
  norm_num [Nat.choose] at h
  linarith

/-- Real Euler–Hurwitz special value $\zeta_{\mathbb{Q}}(1 - i) = -B_i / i \in \mathbb{R}$ for
$i \ge 2$ (`\label{def:brv-lzr-bernoulli}`). -/
@[expose] def ratZetaAtOneSub (i : ℕ) : ℝ :=
  -((bernoulli i : ℝ) / (i : ℝ))

/-- Trivial vanishing `ratZetaAtOneSub (2 * m + 1) = 0` for every $m \ge 1$
(`\label{thm:brv-lzr-bernoulli}`). -/
@[simp] theorem ratZetaAtOneSub_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    ratZetaAtOneSub (2 * m + 1) = 0 := by
  dsimp only [ratZetaAtOneSub]
  rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), Rat.cast_zero, zero_div, neg_zero]

/-- Ground evaluation $\zeta_{\mathbb{Q}}(-1) = -1 / 12$ (`\label{thm:brv-lzr-bernoulli}`). -/
@[simp] theorem ratZetaAtOneSub_two : ratZetaAtOneSub 2 = -1 / 12 := by
  dsimp only [ratZetaAtOneSub]
  rw [bernoulli_two]
  norm_num

/-- **Bridge to Mathlib's Complex `riemannZeta`**: for every integer $i \ge 2$,
$(\mathrm{ratZetaAtOneSub}\, i : \mathbb{C}) = \zeta(1 - i)$ (`\label{thm:brv-lzr-bernoulli}`). -/
theorem ratZetaAtOneSub_coe_complex {i : ℕ} (hi : 2 ≤ i) :
    (ratZetaAtOneSub i : ℂ) = riemannZeta (1 - (i : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
  have hsub : (1 : ℂ) - ((k + 2 : ℕ) : ℂ) = -((k + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hsub, riemannZeta_neg_nat_eq_bernoulli',
    ← bernoulli_eq_bernoulli'_of_ne_one (by omega : k + 1 + 1 ≠ 1)]
  dsimp only [ratZetaAtOneSub]
  push_cast
  ring

/-- **Trivial Zeros of `riemannZeta` at All Negative Even Integers**: for every $m \ge 1$,
$B_{2m+1} = 0$, `ratZetaAtOneSub (2 * m + 1) = 0`, and $\zeta(-2m) = \zeta(1 - (2m + 1)) = 0$
(`\label{thm:brv-lzr-bernoulli}`). -/
theorem riemannZeta_neg_two_mul_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    bernoulli (2 * m + 1) = 0 ∧
      ratZetaAtOneSub (2 * m + 1) = 0 ∧
      riemannZeta (1 - ((2 * m + 1 : ℕ) : ℂ)) = 0 ∧
      riemannZeta (-(2 * (m : ℂ))) = 0 := by
  have hb0 : bernoulli (2 * m + 1) = 0 := bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
  have hr0 : ratZetaAtOneSub (2 * m + 1) = 0 := by
    dsimp only [ratZetaAtOneSub]
    rw [hb0, Rat.cast_zero, zero_div, neg_zero]
  have hz1 : riemannZeta (1 - ((2 * m + 1 : ℕ) : ℂ)) = 0 := by
    rw [← ratZetaAtOneSub_coe_complex (by omega), hr0, Complex.ofReal_zero]
  have hz2 : riemannZeta (-(2 * (m : ℂ))) = 0 := by
    have harg : -(2 * (m : ℂ)) = 1 - ((2 * m + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [harg, hz1]
  exact ⟨hb0, hr0, hz1, hz2⟩

/-- **Strict Alternating Sign and Nonvanishing of $B_{2m}$ and $\zeta(1 - 2m)$ ($m \ge 1$)**:
derived from Euler's series $\sum_{n=1}^\infty n^{-2m} > 0$, $(-1)^{m+1} B_{2m} > 0$,
$B_{2m} \ne 0$, $(-1)^m \zeta_{\mathbb{Q}}(1 - 2m) > 0$, and $\zeta(1 - 2m) \ne 0$ for every
$m \ge 1$ (`\label{thm:brv-lzr-bernoulli}`). -/
theorem even_bernoulli_and_riemannZeta_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    0 < (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) ∧
      bernoulli (2 * m) ≠ 0 ∧
      0 < (-1 : ℝ) ^ m * ratZetaAtOneSub (2 * m) ∧
      riemannZeta (1 - ((2 * m : ℕ) : ℂ)) ≠ 0 := by
  have hm0 : m ≠ 0 := by omega
  have hsum := hasSum_zeta_nat hm0
  have hsummable : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 * m)) := hsum.summable
  have hterm1 : (1 : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * m) := by
    have hle := Summable.le_tsum hsummable 1 (fun k _ ↦ by positivity)
    simpa using hle
  have hval_pos : 0 < (-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) :=
    lt_of_lt_of_le zero_lt_one (hsum.tsum_eq ▸ hterm1)
  have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  have hnum_pos : 0 < (-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) :=
    (div_pos_iff_of_pos_right hfac_pos).mp hval_pos
  have hpi_pos : 0 < (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos Real.pi_pos _)
  have hrew : (-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) =
      ((-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ)) *
        ((2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)) := by ring
  rw [hrew] at hnum_pos
  have hb_sign : 0 < (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) :=
    (mul_pos_iff_of_pos_right hpi_pos).mp hnum_pos
  have hb_ne : bernoulli (2 * m) ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, mul_zero] at hb_sign
    exact lt_irrefl 0 hb_sign
  have hz_sign : 0 < (-1 : ℝ) ^ m * ratZetaAtOneSub (2 * m) := by
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrel : (-1 : ℝ) ^ m * ratZetaAtOneSub (2 * m) =
        ((-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ)) / ((2 * m : ℕ) : ℝ) := by
      dsimp only [ratZetaAtOneSub]
      rw [pow_succ]
      ring
    rw [hrel]
    exact div_pos hb_sign h2m_pos
  have hz_real_ne : ratZetaAtOneSub (2 * m) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hz_sign
    exact lt_irrefl 0 hz_sign
  have hz_cplx_ne : riemannZeta (1 - ((2 * m : ℕ) : ℂ)) ≠ 0 := by
    rw [← ratZetaAtOneSub_coe_complex (by omega)]
    exact Complex.ofReal_ne_zero.mpr hz_real_ne
  exact ⟨hb_sign, hb_ne, hz_sign, hz_cplx_ne⟩

/-- **Euler's Rational $\pi^{2m}$-Period Ratio Theorem**: for every $m \ge 1$,
$\zeta(2m) / \pi^{2m}$ is a nonzero rational number given explicitly by
$(-1)^{m+1} 2^{2m-1} B_{2m} / (2m)! \in \mathbb{Q}^\times$ (`\label{thm:brv-lzr-bernoulli}`). -/
theorem riemannZeta_even_div_pi_pow_eq_rat {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : ℚ, q ≠ 0 ∧
      riemannZeta (2 * (m : ℂ)) / ((Real.pi : ℂ) ^ (2 * m)) = (q : ℂ) := by
  let q : ℚ := (-1 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (2 * m - 1) * bernoulli (2 * m) /
    ((2 * m).factorial : ℚ)
  have hb_ne := (even_bernoulli_and_riemannZeta_ne_zero hm).2.1
  have hfac_ne : ((2 * m).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have hq_ne : q ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hb_ne)
    hfac_ne
  have hpi_ne : ((Real.pi : ℂ) ^ (2 * m)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine ⟨q, hq_ne, ?_⟩
  rw [riemannZeta_two_mul_nat (by omega : m ≠ 0)]
  dsimp only [q]
  push_cast
  field_simp [hpi_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))]

/-- Exact complex Riemann zeta values $\zeta(-1) = -1/12$, $\zeta(-2) = 0$, $\zeta(-3) = 1/120$,
$\zeta(-4) = 0$, and $\zeta(-5) = -1/252$ (`\label{prop:brv-lzr-ground}`). -/
theorem riemannZeta_negative_ground_values :
    (riemannZeta (1 - (2 : ℂ)) = -1 / 12 ∧ riemannZeta (1 - (3 : ℂ)) = 0) ∧
    (riemannZeta (1 - (4 : ℂ)) = 1 / 120 ∧ riemannZeta (1 - (5 : ℂ)) = 0) ∧
    riemannZeta (1 - (6 : ℂ)) = -1 / 252 := by
  have hz2 : riemannZeta (1 - (2 : ℂ)) = -1 / 12 := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, ← ratZetaAtOneSub_coe_complex (by omega)]
    dsimp only [ratZetaAtOneSub]
    rw [bernoulli_two]
    norm_num
  have hz3 : riemannZeta (1 - (3 : ℂ)) = 0 :=
    (riemannZeta_neg_two_mul_eq_zero (m := 1) le_rfl).2.2.1
  have hz4 : riemannZeta (1 - (4 : ℂ)) = 1 / 120 := by
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, ← ratZetaAtOneSub_coe_complex (by omega)]
    dsimp only [ratZetaAtOneSub]
    rw [bernoulli_four_eq]
    norm_num
  have hz5 : riemannZeta (1 - (5 : ℂ)) = 0 :=
    (riemannZeta_neg_two_mul_eq_zero (m := 2) (by omega)).2.2.1
  have hz6 : riemannZeta (1 - (6 : ℂ)) = -1 / 252 := by
    rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, ← ratZetaAtOneSub_coe_complex (by omega)]
    dsimp only [ratZetaAtOneSub]
    rw [bernoulli_six_eq]
    norm_num
  exact ⟨⟨hz2, hz3⟩, ⟨hz4, hz5⟩, hz6⟩

/-! ### 2. Even-Weight Bernoulli–Adams Denominators $w_{2m}(\mathbb{Q})$ -/

/-- Even-weight Harris–Segal / Adams $J$-homomorphism denominator
$w_{2m}(\mathbb{Q}) = \mathrm{den}(B_{2m} / (4m))$ (`\label{def:brv-lzr-bernoulli}`). -/
@[expose] def evenBernoulliCyclotomicDen (m : ℕ) : ℕ :=
  (bernoulli (2 * m) / (4 * (m : ℚ))).den

/-- Exact numerator-denominator product law $w_{2m}(\mathbb{Q}) \cdot |\zeta_{\mathbb{Q}}(1 - 2m)| =
2 |\mathrm{num}(B_{2m} / (4m))| \ge 2$ for all $m \ge 1$, with ground evaluations $w_2(\mathbb{Q}) =
24$, $w_4(\mathbb{Q}) = 240$, $w_6(\mathbb{Q}) = 504$, and $w_{2m}(\mathbb{Q})|\zeta(1 - 2m)| = 2$
for $m \in \{1, 2, 3\}$ (`\label{thm:brv-lzr-bernoulli}`). -/
theorem evenBernoulliCyclotomicDen_zeta_product {m : ℕ} (hm : 1 ≤ m) :
    (evenBernoulliCyclotomicDen m : ℝ) * |ratZetaAtOneSub (2 * m)| =
        2 * ((bernoulli (2 * m) / (4 * (m : ℚ))).num.natAbs : ℝ) ∧
      1 ≤ (bernoulli (2 * m) / (4 * (m : ℚ))).num.natAbs ∧
      evenBernoulliCyclotomicDen 1 = 24 ∧
      evenBernoulliCyclotomicDen 2 = 240 ∧
      evenBernoulliCyclotomicDen 3 = 504 := by
  set r : ℚ := bernoulli (2 * m) / (4 * (m : ℚ))
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne := (even_bernoulli_and_riemannZeta_ne_zero hm).2.1
  have hr_ne : r ≠ 0 := div_ne_zero hb_ne (mul_ne_zero (by norm_num) hm_ne)
  have hnum_pos : 1 ≤ r.num.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr_ne))
  have hzeta_eq : ratZetaAtOneSub (2 * m) = -(2 * (r : ℝ)) := by
    dsimp only [ratZetaAtOneSub, r]
    push_cast
    have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_r]
    ring
  have hr_abs : |(r : ℝ)| = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
    have hnd : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      conv_lhs => rw [← Rat.num_div_den r]
      push_cast
      rfl
    rw [hnd, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      abs_of_pos (Nat.cast_pos.mpr r.den_pos)]
  have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hprod : (evenBernoulliCyclotomicDen m : ℝ) * |ratZetaAtOneSub (2 * m)| =
      2 * (r.num.natAbs : ℝ) := by
    change (r.den : ℝ) * |ratZetaAtOneSub (2 * m)| = 2 * (r.num.natAbs : ℝ)
    rw [hzeta_eq, abs_neg, abs_mul, show |(2 : ℝ)| = 2 by norm_num, hr_abs]
    field_simp [hden_ne]
  have hw2 : evenBernoulliCyclotomicDen 1 = 24 := by
    dsimp only [evenBernoulliCyclotomicDen]
    rw [show 2 * 1 = 2 by omega, bernoulli_two]
    norm_num
  have hw4 : evenBernoulliCyclotomicDen 2 = 240 := by
    dsimp only [evenBernoulliCyclotomicDen]
    rw [show 2 * 2 = 4 by omega, bernoulli_four_eq]
    norm_num
  have hw6 : evenBernoulliCyclotomicDen 3 = 504 := by
    dsimp only [evenBernoulliCyclotomicDen]
    rw [show 2 * 3 = 6 by omega, bernoulli_six_eq]
    norm_num
  exact ⟨hprod, hnum_pos, hw2, hw4, hw6⟩

/-! ### 3. Commensurability Invariance of Rational Period-Covolume Quotients -/

/-- **$\mathrm{GL}_r(\mathbb{Q})$-Commensurability Invariance of Rational Period-Covolume Ratios**:
if two full-rank Euclidean lattice frames $B_1, B_2$ in $\mathbb{R}^r$ share a common finite-index
sublattice $M_1 \cdot B_1 = M_2 \cdot B_2$ ($\det M_1, \det M_2 \ne 0$), then for every $z \in
\mathbb{R}$ and period $D > 0$,
$(z / D) / \mathrm{covol}(B_2) = \frac{|\det M_2|_{\mathbb{N}}}{|\det M_1|_{\mathbb{N}}} \cdot
((z / D) / \mathrm{covol}(B_1))$, so nonzero rationality of $(z / D) / \mathrm{covol}(B)$ is
preserved across the entire commensurability class (`\label{thm:brv-lzr-commensurable}`). -/
theorem rational_period_covolume_commensurable_invariance {r : ℕ}
    {B₁ B₂ : FullRankLatticeBasis r}
    (hB₁ : IsFullRankDiscreteLattice B₁) (hB₂ : IsFullRankDiscreteLattice B₂)
    {M₁ M₂ : Matrix (Fin r) (Fin r) ℤ} (hM₁ : M₁.det ≠ 0) (hM₂ : M₂.det ≠ 0)
    (hcomm : reindexedLatticeBasis M₁ B₁ = reindexedLatticeBasis M₂ B₂)
    (z D : ℝ) :
    (z / D) / latticeCovolume B₂ =
        (((M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ) : ℚ) : ℝ) *
          ((z / D) / latticeCovolume B₁) ∧
      ((∃ q₁ : ℚ, q₁ ≠ 0 ∧ (z / D) / latticeCovolume B₁ = (q₁ : ℝ)) ↔
        (∃ q₂ : ℚ, q₂ ≠ 0 ∧ (z / D) / latticeCovolume B₂ = (q₂ : ℝ))) := by
  obtain ⟨hrat, hpos⟩ := commensurable_lattice_covolume_rat_ratio hB₁ hB₂ hM₁ hM₂ hcomm
  have hB₁_ne : latticeCovolume B₁ ≠ 0 := ne_of_gt ((latticeCovolume_pos_iff B₁).mpr hB₁)
  have hB₂_ne : latticeCovolume B₂ ≠ 0 := ne_of_gt ((latticeCovolume_pos_iff B₂).mpr hB₂)
  have hM₁_ne_q : (M₁.det.natAbs : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hM₁)
  have hM₂_ne_q : (M₂.det.natAbs : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hM₂)
  have hscale : (z / D) / latticeCovolume B₂ =
      (((M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ) : ℚ) : ℝ) *
        ((z / D) / latticeCovolume B₁) := by
    calc (z / D) / latticeCovolume B₂
        = (latticeCovolume B₁ / latticeCovolume B₂) * ((z / D) / latticeCovolume B₁) := by
            field_simp [hB₁_ne, hB₂_ne]
      _ = (((M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ) : ℚ) : ℝ) *
            ((z / D) / latticeCovolume B₁) := by
            rw [hrat]
  refine ⟨hscale, ⟨fun ⟨q₁, hq₁, heq₁⟩ ↦ ?_, fun ⟨q₂, hq₂, heq₂⟩ ↦ ?_⟩⟩
  · refine ⟨((M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ)) * q₁,
      mul_ne_zero (ne_of_gt hpos) hq₁, ?_⟩
    rw [hscale, heq₁, Rat.cast_mul]
  · refine ⟨((M₁.det.natAbs : ℚ) / (M₂.det.natAbs : ℚ)) * q₂,
      mul_ne_zero (div_ne_zero hM₁_ne_q hM₂_ne_q) hq₂, ?_⟩
    rw [hscale] at heq₂
    have hfac_ne : (((M₂.det.natAbs : ℚ) / (M₁.det.natAbs : ℚ) : ℚ) : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (ne_of_gt hpos)
    apply mul_left_cancel₀ hfac_ne
    rw [heq₂, ← Rat.cast_mul]
    congr 1
    field_simp [hM₁_ne_q, hM₂_ne_q]

/-! ### 4. Canonical Dedekind Analytic Class Number Residue at $s = 0$ -/

/-- Classical Dedekind analytic class number leading Taylor coefficient at $s = 0$:
$\zeta_F^*(0) = -h_F R_F / w_F$, defined directly from Mathlib's `NumberField.classNumber F`,
`NumberField.Units.regulator F`, and `NumberField.Units.torsionOrder F`
(`\label{def:brv-lzr-pole}`). -/
@[expose] def dedekindZetaZeroResidue (F : Type*) [Field F] [NumberField F] : ℝ :=
  -((NumberField.classNumber F : ℝ) * NumberField.Units.regulator F /
    (NumberField.Units.torsionOrder F : ℝ))

/-- For every number field $F$, $w_F = |\mu(F)|$ is even and satisfies $w_F \ge 2$, and
`dedekindZetaZeroResidue F < 0` (`\label{thm:brv-lzr-pole}`). -/
theorem even_torsionOrder_and_dedekindResidue_neg (F : Type*) [Field F] [NumberField F] :
    Even (NumberField.Units.torsionOrder F) ∧
      2 ≤ NumberField.Units.torsionOrder F ∧
      dedekindZetaZeroResidue F < 0 := by
  have hev : Even (NumberField.Units.torsionOrder F) := NumberField.Units.even_torsionOrder F
  have hpos : 0 < NumberField.Units.torsionOrder F := NumberField.Units.torsionOrder_pos F
  have hge2 : 2 ≤ NumberField.Units.torsionOrder F := by
    rcases hev with ⟨k, hk⟩
    omega
  have hh_pos : 0 < (NumberField.classNumber F : ℝ) :=
    Nat.cast_pos.mpr (NumberField.classNumber_pos F)
  have hreg_pos : 0 < NumberField.Units.regulator F := NumberField.Units.regulator_pos F
  have hw_pos : 0 < (NumberField.Units.torsionOrder F : ℝ) := Nat.cast_pos.mpr hpos
  have hneg : dedekindZetaZeroResidue F < 0 :=
    neg_lt_zero.mpr (div_pos (mul_pos hh_pos hreg_pos) hw_pos)
  exact ⟨hev, hge2, hneg⟩

/-- Whenever a number field $F$ has at least one real place ($r_1(F) \ge 1$, in particular when $F$
is totally real), $w_F = |\mu(F)| = 2$ (`\label{thm:brv-lzr-pole}`). -/
theorem torsionOrder_eq_two_of_realPlaceCount_pos {F : Type*} [Field F] [NumberField F]
    (hr1 : 1 ≤ realPlaceCount F) :
    NumberField.Units.torsionOrder F = 2 := by
  have hge2 := (even_torsionOrder_and_dedekindResidue_neg F).2.1
  by_contra hne2
  have hgt2 : 2 < NumberField.Units.torsionOrder F := by omega
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := NumberField.Units.torsion F)
  let ζF : F := (((ζ : (𝓞 F)ˣ) : 𝓞 F) : F)
  have hord : orderOf ζF = NumberField.Units.torsionOrder F := by
    have h1 : orderOf (ζ : (𝓞 F)ˣ) = orderOf ζ := Subgroup.orderOf_coe ζ
    have h2 : orderOf ζF = orderOf (ζ : (𝓞 F)ˣ) :=
      orderOf_injective ((algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom (𝓞 F)))
        (NumberField.Units.coe_injective F) (ζ : (𝓞 F)ˣ)
    rw [h2, h1, hζ, NumberField.Units.torsionOrder]
  have hprim : IsPrimitiveRoot ζF (NumberField.Units.torsionOrder F) :=
    hord ▸ IsPrimitiveRoot.orderOf ζF
  have hzero : realPlaceCount F = 0 :=
    NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hgt2 hprim
  omega

/-- **Exact Rational Analytic Class Number Evaluation at $s = 0$**:
over $\mathbb{Q}$, `NumberField.classNumber ℚ = 1`, `NumberField.Units.regulator ℚ = 1`,
`NumberField.Units.torsionOrder ℚ = 2`, and
`(dedekindZetaZeroResidue ℚ : ℂ) = -1/2 = riemannZeta 0` (`\label{prop:brv-lzr-ground}`). -/
theorem dedekindZetaZeroResidue_rat_eq_riemannZeta_zero :
    NumberField.classNumber ℚ = 1 ∧
      NumberField.Units.regulator ℚ = 1 ∧
      NumberField.Units.torsionOrder ℚ = 2 ∧
      dedekindZetaZeroResidue ℚ = -1 / 2 ∧
      (dedekindZetaZeroResidue ℚ : ℂ) = riemannZeta 0 := by
  have hpir : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
      Rat.ringOfIntegersEquiv.symm.surjective
  have hh1 : NumberField.classNumber ℚ = 1 :=
    NumberField.classNumber_eq_one_iff.mpr hpir
  have hreg1 : NumberField.Units.regulator ℚ = 1 := by
    have hcard1 : Fintype.card (InfinitePlace ℚ) = 1 :=
      (card_infinitePlace_eq_infinitePlaceCount ℚ).trans infinitePlaceCount_rat
    have hsub : Subsingleton (InfinitePlace ℚ) :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
    have hempty : IsEmpty {w : InfinitePlace ℚ // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} :=
      ⟨fun ⟨w, hw⟩ ↦ hw (@Subsingleton.elim _ hsub w _)⟩
    rw [NumberField.Units.regulator_eq_det']
    have h1 : ∀ {n : Type} (ft : Fintype n) (d : DecidableEq n) (_ : IsEmpty n) (M : Matrix n n ℝ),
        |@Matrix.det n d ft ℝ _ M| = 1 := fun {n} ft d hn M ↦ by
      rw [@Matrix.det_isEmpty n d ft ℝ _ hn M, abs_one]
    exact h1 _ _ hempty _
  have hw2 : NumberField.Units.torsionOrder ℚ = 2 :=
    torsionOrder_eq_two_of_realPlaceCount_pos (by rw [realPlaceCount_rat])
  have hres : dedekindZetaZeroResidue ℚ = -1 / 2 := by
    dsimp only [dedekindZetaZeroResidue]
    rw [hh1, hreg1, hw2]
    norm_num
  have hzeta : (dedekindZetaZeroResidue ℚ : ℂ) = riemannZeta 0 := by
    rw [hres, riemannZeta_zero]
    push_cast
    ring
  exact ⟨hh1, hreg1, hw2, hres, hzeta⟩

end PaperLib.NumberTheory.Iwasawa.BorelRegulatorVolume.LichtenbaumZetaResidue
