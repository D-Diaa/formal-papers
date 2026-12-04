/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
import PaperLib.NumberTheory.LSeries.IntegratedExplicitFormula

/-!
# Integrated Explicit Formula for Chebyshev's Function `ψ₁(x)`

This module proves Ingham's exact integrated explicit formula for
`ψ₁(x) = ∫ t in 0..x, Chebyshev.psi t` and derives unconditional summability and comparison bounds
for `ψ(x) - θ(x)`, together with conditional `RiemannHypothesis` bounds
`ψ₁(x) - x²/2 = O(x^(3/2))`, `ψ(x) - x = O(√x (log x)²)`, and `θ(x) - x = O(√x (log x)²)`.

## Main results

- `PaperLib.LSeries.chebyshev_psi1_explicit_formula`: Ingham's exact integrated explicit formula
  for `∫ t in 0..x, Chebyshev.psi t` (`x > 1`).
- `PaperLib.LSeries.summable_psi1_zeroTerm`: unconditional absolute summability of the nontrivial
  zero sum `∑' i, x^(ρᵢ + 1) / (ρᵢ (ρᵢ + 1))`.
- `PaperLib.LSeries.psi_sub_theta_le`: unconditional explicit bound
  `0 ≤ ψ(x) - θ(x) ≤ (log 4 + 6) √x` for all `x ≥ 2`.
- `PaperLib.LSeries.abs_psi1_sub_half_sq_le_of_rh`: conditional bound
  `|ψ₁(x) - x²/2| ≤ C x^(3/2)` under `RiemannHypothesis`.
- `PaperLib.LSeries.abs_psi_sub_id_le_of_rh` and `PaperLib.LSeries.abs_theta_sub_id_le_of_rh`:
  conditional `O(√x (log x)²)` error bounds for `ψ(x)` and `θ(x)` under `RiemannHypothesis`.

## References

- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics and
  Mathematical Physics 30, Cambridge University Press, Chapter IV, Theorem 28, pp. 73–76,
  ISBN `0-521-39789-8`, zbMATH `0006.39702` / `0715.11045`, MR `1074573`.
- E. Landau (1909), *Handbuch der Lehre von der Verteilung der Primzahlen*, Teubner, Vol. 1,
  §91, pp. 345–353.
- H. L. Montgomery and R. C. Vaughan (2006), *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Chapter 12,
  Exercise 12.1.1(b), ISBN `978-0-521-84903-6`, DOI `10.1017/cbo9780511618314`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators

namespace PaperLib.LSeries

/-! ### 1. Unconditional Summability, Elementary `ψ - θ` Bounds, and Sharpness -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (s := t a) (t := s.biUnion t) hf, ih]

/-- For every nontrivial zero `ρ`, `‖ρ‖ ≤ ‖ρ + 1‖` since `0 < Re ρ`. -/
theorem norm_zetaZeroVal_le_norm_add_one (i : Complex.ZetaZeroIdx) :
    ‖Complex.zetaZeroVal i‖ ≤ ‖Complex.zetaZeroVal i + 1‖ := by
  have hre : 0 < (Complex.zetaZeroVal i).re := (Complex.zetaZeroVal_mem_criticalStrip i).1
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  nlinarith

/-- For every nontrivial zero `ρ`, `ρ + 1 ≠ 0`. -/
theorem zetaZeroVal_add_one_ne_zero (i : Complex.ZetaZeroIdx) :
    Complex.zetaZeroVal i + 1 ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [(Complex.zetaZeroVal_mem_criticalStrip i).1]

private lemma inv_norm_zetaZeroVal_mul_add_one_le (i : Complex.ZetaZeroIdx) :
    (‖Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)‖)⁻¹ ≤
      (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
  have hnorm_pos : 0 < ‖Complex.zetaZeroVal i‖ :=
    norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
  have hden_le : ‖Complex.zetaZeroVal i‖ ^ 2 ≤
      ‖Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1)‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left (norm_zetaZeroVal_le_norm_add_one i) hnorm_pos.le
  exact inv_anti₀ (sq_pos_of_pos hnorm_pos) hden_le

/-- For every `x > 0`, the nontrivial zero series `∑' i, x^(ρᵢ + 1) / (ρᵢ (ρᵢ + 1))` is
unconditionally absolutely summable. -/
theorem summable_psi1_zeroTerm {x : ℝ} (hx : 0 < x) :
    Summable (fun i : Complex.ZetaZeroIdx ↦
      ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) := by
  refine Summable.of_norm_bounded (g := fun i : Complex.ZetaZeroIdx ↦
      max (x ^ (2 : ℝ)) (x ^ (1 : ℝ)) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) ?_ ?_
  · exact Complex.summable_zetaZeroVal_inv_norm_sq.mul_left _
  · intro i
    have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
    have hcpow : ‖(x : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ =
        x ^ ((Complex.zetaZeroVal i).re + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp
    have hpow_le : x ^ ((Complex.zetaZeroVal i).re + 1) ≤ max (x ^ (2 : ℝ)) (x ^ (1 : ℝ)) := by
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1
          (by linarith [hstrip.2])).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le
          (by linarith [hstrip.1])).trans (le_max_right _ _)
    rw [norm_div, hcpow, div_eq_mul_inv]
    exact mul_le_mul hpow_le (inv_norm_zetaZeroVal_mul_add_one_le i)
      (inv_nonneg.mpr (norm_nonneg _)) (le_trans (by positivity) (le_max_left _ _))

/-- Unconditional elementary lower bound `0 ≤ ψ(x) - θ(x)`. -/
theorem theta_le_psi (x : ℝ) : Chebyshev.theta x ≤ Chebyshev.psi x := by
  by_cases hx : 2 ≤ x
  · rw [Chebyshev.psi_eq_theta_add_sum_theta hx]
    have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 2 ⌊Real.log x / Real.log 2⌋₊,
        Chebyshev.theta (x ^ (1 / (n : ℝ))) :=
      Finset.sum_nonneg fun _ _ ↦ Chebyshev.theta_nonneg _
    linarith
  · push Not at hx
    rw [Chebyshev.theta_eq_zero_of_lt_two hx, Chebyshev.psi_eq_zero_of_lt_two hx]

/-- Unconditional elementary upper bound `ψ(x) - θ(x) ≤ (log 4 + 6) √x` for `x ≥ 2`. -/
theorem psi_sub_theta_le {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (Real.log 4 + 6) * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  rw [Chebyshev.psi_eq_theta_add_sum_theta hx, add_sub_cancel_left]
  set N := ⌊Real.log x / Real.log 2⌋₊
  rcases le_or_gt 2 N with h2N | hN2
  · have hsplit : ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ (1 / (n : ℝ))) =
        Chebyshev.theta (x ^ (1 / (2 : ℝ))) +
          ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ (1 / (n : ℝ))) := by
      have hmem : 2 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨le_rfl, h2N⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase : (Finset.Icc 2 N).erase 2 = Finset.Icc 3 N := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
      rw [herase]
      norm_num
    rw [hsplit]
    have hterm2 : Chebyshev.theta (x ^ (1 / (2 : ℝ))) ≤ Real.log 4 * Real.sqrt x := by
      rw [← Real.sqrt_eq_rpow]
      exact Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)
    have htail : ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ (1 / (n : ℝ))) ≤
        6 * Real.sqrt x := by
      have heach : ∀ n ∈ Finset.Icc 3 N,
          Chebyshev.theta (x ^ (1 / (n : ℝ))) ≤ Real.log 4 * x ^ (1 / (3 : ℝ)) := by
        intro n hn
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hle1 : Chebyshev.theta (x ^ (1 / (n : ℝ))) ≤ Real.log 4 * x ^ (1 / (n : ℝ)) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx_pos.le _)
        have hpow : x ^ (1 / (n : ℝ)) ≤ x ^ (1 / (3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (one_div_le_one_div_of_le (by norm_num) hn3)
        exact hle1.trans (mul_le_mul_of_nonneg_left hpow (Real.log_nonneg (by norm_num)))
      have hsum_le : ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ (1 / (n : ℝ))) ≤
          ((Finset.Icc 3 N).card : ℝ) * (Real.log 4 * x ^ (1 / (3 : ℝ))) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ heach
      have hcard : ((Finset.Icc 3 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
        have h1 : (Finset.Icc 3 N).card ≤ N := by rw [Nat.card_Icc]; omega
        have h2 : (N : ℝ) ≤ Real.log x / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
        exact (Nat.cast_le.mpr h1).trans h2
      have hlog4 : Real.log 4 / Real.log 2 = 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow, Nat.cast_ofNat]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hlog2]
      have hprod : (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / (3 : ℝ))) =
          2 * (Real.log x * x ^ (1 / (3 : ℝ))) := by
        calc (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / (3 : ℝ)))
            = (Real.log 4 / Real.log 2) * (Real.log x * x ^ (1 / (3 : ℝ))) := by ring
          _ = 2 * (Real.log x * x ^ (1 / (3 : ℝ))) := by rw [hlog4]
      have hlogx_le : Real.log x ≤ 3 * x ^ (1 / (6 : ℝ)) := by
        have hu_pos : 0 < x ^ (1 / (6 : ℝ)) := Real.rpow_pos_of_pos hx_pos _
        have h1 : Real.log (x ^ (1 / (6 : ℝ)) / 2) ≤ x ^ (1 / (6 : ℝ)) / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hu_pos.ne' two_ne_zero, Real.log_rpow hx_pos] at h1
        have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have hrpow_mul : x ^ (1 / (6 : ℝ)) * x ^ (1 / (3 : ℝ)) = Real.sqrt x := by
        rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
        congr 1; norm_num
      have hstep : 2 * (Real.log x * x ^ (1 / (3 : ℝ))) ≤ 6 * Real.sqrt x := by
        have h1 : Real.log x * x ^ (1 / (3 : ℝ)) ≤ (3 * x ^ (1 / (6 : ℝ))) * x ^ (1 / (3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlogx_le (Real.rpow_nonneg hx_pos.le _)
        rw [mul_assoc, hrpow_mul] at h1
        linarith
      exact hsum_le.trans
        ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans (hprod ▸ hstep))
    linarith
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity

/-- Base-case check (under standard Lean axioms): for `0 ≤ x ≤ 2`, `∫ t in 0..x, ψ(t) = 0`. -/
private lemma intervalIntegral_psi_eq_zero_of_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    ∫ t in (0 : ℝ)..x, Chebyshev.psi t = 0 := by
  have hae : ∀ t ∈ Set.Ioo (0 : ℝ) x, Chebyshev.psi t = 0 := fun t ht ↦
    Chebyshev.psi_eq_zero_of_lt_two (ht.2.trans_le hx2)
  rw [intervalIntegral.integral_of_le hx0]
  have heq : EqOn Chebyshev.psi (fun _ ↦ (0 : ℝ)) (Set.Ioo 0 x) := fun t ht ↦ hae t ht
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
  simpa using MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq

/-- Hypothesis-sharpness check (under standard Lean axioms): the trivial-zero closed form
`f(x) = (1/2) log((x+1)/(x-1)) + (x/2) log(1 - x⁻¹²)` totalizes to `0` at `x = 1`, whereas its
right limit as `x → 1⁺` is `log 2 > 0`, showing why `1 < x` cannot be weakened to `1 ≤ x`. -/
private lemma trivialZeroTerm_at_one_ne_log_two :
    (1 / 2 * Real.log (((1 : ℝ) + 1) / (1 - 1)) +
      (1 : ℝ) / 2 * Real.log (1 - (1 : ℝ)⁻¹ ^ 2)) ≠ Real.log 2 := by
  have hval : (1 / 2 * Real.log (((1 : ℝ) + 1) / (1 - 1)) +
      (1 : ℝ) / 2 * Real.log (1 - (1 : ℝ)⁻¹ ^ 2)) = 0 := by
    norm_num
  rw [hval]
  exact (Real.log_pos one_lt_two).ne

/-! ### 2. Ingham's Exact Integrated Explicit Formula for `ψ₁(x)` -/

/-- **Ingham's exact integrated explicit formula for `ψ₁(x) = ∫ t in 0..x, ψ(t)`**: for every
$x > 1$,
$$\int_0^x \psi(t)\,dt = \frac{x^2}{2} - \mathrm{Re}\sum_{\rho} \frac{x^{\rho + 1}}{\rho(\rho + 1)}
  - x \log(2\pi) + \mathrm{Re}\frac{\zeta'}{\zeta}(-1)
  - \left(\frac{1}{2}\log\frac{x + 1}{x - 1} + \frac{x}{2}\log(1 - x^{-2})\right),$$
where the sum runs over all nontrivial zeros $\rho$ of $\zeta$ counted with multiplicity
(`Complex.ZetaZeroIdx`) and converges absolutely.

References:
- A. E. Ingham (1932), *The Distribution of Prime Numbers*, Cambridge Tracts in Mathematics and
  Mathematical Physics 30, Cambridge University Press, Chapter IV, Theorem 28, pp. 73–76,
  ISBN `0-521-39789-8`, zbMATH `0006.39702` / `0715.11045`, MR `1074573`.
- E. Landau (1909), *Handbuch der Lehre von der Verteilung der Primzahlen*, Teubner, Vol. 1,
  §91, pp. 345–353.
- H. L. Montgomery and R. C. Vaughan (2006), *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Chapter 12,
  Exercise 12.1.1(b), ISBN `978-0-521-84903-6`, DOI `10.1017/cbo9780511618314`. -/
theorem chebyshev_psi1_explicit_formula {x : ℝ} (hx : 1 < x) :
    ∫ t in (0 : ℝ)..x, Chebyshev.psi t =
      x ^ 2 / 2 -
        (∑' i : Complex.ZetaZeroIdx,
          ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
        x * Real.log (2 * Real.pi) +
        (logDeriv riemannZeta (-1)).re -
        (1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2)) :=
  integral_psi_eq_explicit_formula hx

/-! ### 3. Conditional `RiemannHypothesis` Bounds for `ψ₁(x)`, `ψ(x)`, and `θ(x)` -/

/-- For `x ≥ 2`, the trivial-zero closed form `1/2 * log((x+1)/(x-1)) + x/2 * log(1 - x⁻¹²)` is
bounded in absolute value by `2 / x`. -/
theorem abs_trivialZeroTerm_le {x : ℝ} (hx : 2 ≤ x) :
    |1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2)| ≤ 2 / x := by
  have hx_pos : 0 < x := by linarith
  have hx_sub_pos : 0 < x - 1 := by linarith
  have hxinv_le : x⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hx_pos (by norm_num)]
    linarith
  have hxinv_nn : 0 ≤ x⁻¹ := by positivity
  have h1m_ge : (3 : ℝ) / 4 ≤ 1 - x⁻¹ ^ 2 := by nlinarith
  have h1m_pos : 0 < 1 - x⁻¹ ^ 2 := by linarith
  have h1m_le1 : 1 - x⁻¹ ^ 2 ≤ 1 := by nlinarith
  have h1 : 0 ≤ 1 / 2 * Real.log ((x + 1) / (x - 1)) := by
    have hgt : 1 ≤ (x + 1) / (x - 1) := by rw [one_le_div hx_sub_pos]; linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg hgt)
  have h2 : 1 / 2 * Real.log ((x + 1) / (x - 1)) ≤ 2 / x := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx_sub_pos)
    have hsub : (x + 1) / (x - 1) - 1 = 2 / (x - 1) := by field_simp [hx_sub_pos.ne']; ring
    rw [hsub] at hlog
    have hle : 1 / (x - 1) ≤ 2 / x := by
      rw [div_le_div_iff₀ hx_sub_pos hx_pos]; linarith
    have hhalf : 1 / 2 * (2 / (x - 1)) = 1 / (x - 1) := by ring
    linarith
  have h3_nonpos : x / 2 * Real.log (1 - x⁻¹ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos h1m_pos.le h1m_le1)
  have h3_ge : -(1 / x) ≤ x / 2 * Real.log (1 - x⁻¹ ^ 2) := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
    rw [Real.log_inv] at hlog
    have hsub : (1 - x⁻¹ ^ 2)⁻¹ - 1 = x⁻¹ ^ 2 / (1 - x⁻¹ ^ 2) := by
      rw [inv_eq_one_div, div_sub_one h1m_pos.ne']
      ring
    rw [hsub] at hlog
    have hbound : x⁻¹ ^ 2 / (1 - x⁻¹ ^ 2) ≤ (4 / 3) * x⁻¹ ^ 2 := by
      rw [div_le_iff₀ h1m_pos]; nlinarith
    have hlog_ge : -((4 / 3) * x⁻¹ ^ 2) ≤ Real.log (1 - x⁻¹ ^ 2) := by linarith
    have hmul : x / 2 * -((4 / 3) * x⁻¹ ^ 2) ≤ x / 2 * Real.log (1 - x⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hsimp : x / 2 * -((4 / 3) * x⁻¹ ^ 2) = -(2 / 3) / x := by
      field_simp [hx_pos.ne']; ring
    rw [hsimp] at hmul
    have hle_div : (2 / 3 : ℝ) / x ≤ 1 / x :=
      div_le_div_of_nonneg_right (by norm_num) hx_pos.le
    have hneg_eq : -(2 / 3 : ℝ) / x = -((2 / 3 : ℝ) / x) := by ring
    linarith
  have h2x_ge : (1 : ℝ) / x ≤ 2 / x := div_le_div_of_nonneg_right (by norm_num) hx_pos.le
  rw [abs_le]
  constructor <;> linarith

/-- Under `RiemannHypothesis`, `|ψ₁(x) - x²/2| ≤ C x^(3/2)` for all `x ≥ 2`. -/
theorem abs_psi1_sub_half_sq_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∫ t in (0 : ℝ)..x, Chebyshev.psi t) - x ^ 2 / 2| ≤ C * x ^ ((3 : ℝ) / 2) := by
  let S : ℝ := ∑' i : Complex.ZetaZeroIdx, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let C : ℝ := S + Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| + 1
  have hlog2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  rw [chebyshev_psi1_explicit_formula hx1]
  have hzero_le : ‖∑' i : Complex.ZetaZeroIdx,
      ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤
      S * x ^ ((3 : ℝ) / 2) := by
    have hnorm := norm_tsum_le_tsum_norm (summable_psi1_zeroTerm hx_pos).norm
    have hterm : ∀ i : Complex.ZetaZeroIdx,
        ‖((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤
        x ^ ((3 : ℝ) / 2) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
      intro i
      have hre : (Complex.zetaZeroVal i).re = 1 / 2 :=
        Complex.zetaZeroVal_re_eq_half_of_rh hRH i
      have hcpow : ‖(x : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ = x ^ ((3 : ℝ) / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp [hre]; norm_num
      rw [norm_div, hcpow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_norm_zetaZeroVal_mul_add_one_le i)
        (Real.rpow_nonneg hx_pos.le _)
    have htsum := (summable_psi1_zeroTerm hx_pos).norm.tsum_le_tsum hterm
      (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left _)
    rw [tsum_mul_left, mul_comm] at htsum
    exact hnorm.trans htsum
  have hre_le : |(∑' i : Complex.ZetaZeroIdx,
      ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re| ≤
      S * x ^ ((3 : ℝ) / 2) :=
    (Complex.abs_re_le_norm _).trans hzero_le
  have htriv : |1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2)| ≤ 1 := by
    have := abs_trivialZeroTerm_le hx
    have : 2 / x ≤ 1 := by rw [div_le_one hx_pos]; linarith
    linarith
  have hx_le : x ≤ x ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1_le : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 2) := by linarith
  have hsimp : x ^ 2 / 2 -
      (∑' i : Complex.ZetaZeroIdx,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
      x * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
      (1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2)) - x ^ 2 / 2 =
      -(∑' i : Complex.ZetaZeroIdx,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
      x * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
      (1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2)) := by ring
  rw [hsimp]
  have habs_xlog : |x * Real.log (2 * Real.pi)| = x * Real.log (2 * Real.pi) :=
    abs_of_pos (by positivity)
  have htri : |-(∑' i : Complex.ZetaZeroIdx,
      ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
        (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
      x * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
      (1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2))| ≤
      |(∑' i : Complex.ZetaZeroIdx,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re| +
      x * Real.log (2 * Real.pi) + |(logDeriv riemannZeta (-1)).re| +
      |1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2)| := by
    have h := abs_sub
      (-(∑' i : Complex.ZetaZeroIdx,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
        x * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re)
      (1 / 2 * Real.log ((x + 1) / (x - 1)) + x / 2 * Real.log (1 - x⁻¹ ^ 2))
    have h' := abs_add_le
      (-(∑' i : Complex.ZetaZeroIdx,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
        x * Real.log (2 * Real.pi))
      (logDeriv riemannZeta (-1)).re
    have h'' := abs_sub
      (-(∑' i : Complex.ZetaZeroIdx,
        ((x : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re)
      (x * Real.log (2 * Real.pi))
    rw [abs_neg, habs_xlog] at h''
    linarith
  have hfin : S * x ^ ((3 : ℝ) / 2) + x * Real.log (2 * Real.pi) +
      |(logDeriv riemannZeta (-1)).re| + 1 ≤ C * x ^ ((3 : ℝ) / 2) := by
    simp only [C]
    nlinarith [abs_nonneg (logDeriv riemannZeta (-1)).re]
  linarith

/-! ### 4. `intervalIntegrable_psi` and Conditional `O(√x (log x)²)` Bounds -/

/-- Helper: `IntervalIntegrable Chebyshev.psi volume a b` for any `a b : ℝ`, since `ψ` is
monotone. -/
theorem intervalIntegrable_psi (a b : ℝ) : IntervalIntegrable Chebyshev.psi volume a b :=
  Chebyshev.psi_mono.intervalIntegrable

/-- Helper: sum of `1 / ‖ρ‖` over nontrivial zeros with `|Im ρ| ≤ Y` is `O((log Y)²)` for
`Y ≥ 2`. -/
private lemma exists_sum_inv_im_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
      ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-Y) Y).toFinset,
        (‖Complex.zetaZeroVal i‖)⁻¹ ≤ C * (Real.log Y) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_zeroCount_strip_unit_le
  have hfin1 : {i : Complex.ZetaZeroIdx | (Complex.zetaZeroVal i).im ∈ Set.Icc (-1 : ℝ) 1}.Finite :=
    Complex.finite_zetaZeroIdx_im_mem_Icc (-1) 1
  have hex_lb : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Complex.ZetaZeroIdx, δ ≤ ‖Complex.zetaZeroVal i‖ := by
    let F := hfin1.toFinset
    by_cases hne : F.Nonempty
    · let m := F.inf' hne (fun i ↦ ‖Complex.zetaZeroVal i‖)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        exact fun i _ ↦ norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
      refine ⟨min 1 m, lt_min one_pos hm_pos, fun i ↦ ?_⟩
      by_cases hi : i ∈ F
      · exact (min_le_right 1 m).trans (Finset.inf'_le _ hi)
      · have hnot : ¬ (Complex.zetaZeroVal i).im ∈ Set.Icc (-1 : ℝ) 1 := by
          simpa [F] using hi
        have him : 1 ≤ |(Complex.zetaZeroVal i).im| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact (min_le_left 1 m).trans (him.trans (Complex.abs_im_le_norm _))
    · refine ⟨1, one_pos, fun i ↦ ?_⟩
      have hi : i ∉ F := by simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hnot : ¬ (Complex.zetaZeroVal i).im ∈ Set.Icc (-1 : ℝ) 1 := by simpa [F] using hi
      have him : 1 ≤ |(Complex.zetaZeroVal i).im| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact him.trans (Complex.abs_im_le_norm _)
  obtain ⟨δ, hδ_pos, hδ⟩ := hex_lb
  let K₁ : ℝ := (hfin1.toFinset.card : ℝ) * δ⁻¹
  let C : ℝ := (K₁ + 40 * C₀) / (Real.log 2) ^ 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C, by positivity, fun Y hY ↦ ?_⟩
  set N := ⌊Y⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hY
  have hN_le_Y : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
  let FY := (Complex.finite_zetaZeroIdx_im_mem_Icc (-Y) Y).toFinset
  let S_pos (k : ℕ) := (Complex.finite_zetaZeroIdx_im_mem_Icc (k : ℝ) ((k : ℝ) + 1)).toFinset
  let S_neg (k : ℕ) :=
    (Complex.finite_zetaZeroIdx_im_mem_Icc (-((k : ℝ) + 1)) (-((k : ℝ) + 1) + 1)).toFinset
  have hsub : FY ⊆ hfin1.toFinset ∪
      ((Finset.Icc 1 N).biUnion S_pos ∪ (Finset.Icc 1 N).biUnion S_neg) := by
    intro i hi
    simp only [FY, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
    by_cases h1 : (Complex.zetaZeroVal i).im ∈ Set.Icc (-1 : ℝ) 1
    · exact Finset.mem_union_left _ (by simpa using h1)
    · apply Finset.mem_union_right
      simp only [Set.mem_Icc, not_and_or, not_le] at h1
      rcases h1 with hneg | hpos
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨⌊-(Complex.zetaZeroVal i).im⌋₊, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          exact ⟨Nat.le_floor (by push_cast; linarith), Nat.floor_mono (by linarith [hi.1])⟩
        · simp only [S_neg, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
          have hfl := Nat.floor_le (by linarith : (0 : ℝ) ≤ -(Complex.zetaZeroVal i).im)
          have hlt := Nat.lt_floor_add_one (-(Complex.zetaZeroVal i).im)
          exact ⟨by linarith, by linarith⟩
      · apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        refine ⟨⌊(Complex.zetaZeroVal i).im⌋₊, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          exact ⟨Nat.le_floor (by push_cast; linarith), Nat.floor_mono hi.2⟩
        · simp only [S_pos, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
          exact ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one _).le⟩
  have hsum_le : ∑ i ∈ FY, (‖Complex.zetaZeroVal i‖)⁻¹ ≤
      ∑ i ∈ hfin1.toFinset, (‖Complex.zetaZeroVal i‖)⁻¹ +
        (∑ k ∈ Finset.Icc 1 N, ∑ i ∈ S_pos k, (‖Complex.zetaZeroVal i‖)⁻¹ +
          ∑ k ∈ Finset.Icc 1 N, ∑ i ∈ S_neg k, (‖Complex.zetaZeroVal i‖)⁻¹) := by
    have hnn : ∀ i : Complex.ZetaZeroIdx, 0 ≤ (‖Complex.zetaZeroVal i‖)⁻¹ := fun _ ↦ by positivity
    calc ∑ i ∈ FY, (‖Complex.zetaZeroVal i‖)⁻¹
        ≤ ∑ i ∈ hfin1.toFinset ∪
            ((Finset.Icc 1 N).biUnion S_pos ∪ (Finset.Icc 1 N).biUnion S_neg),
            (‖Complex.zetaZeroVal i‖)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hnn i
      _ ≤ ∑ i ∈ hfin1.toFinset, (‖Complex.zetaZeroVal i‖)⁻¹ +
            ∑ i ∈ (Finset.Icc 1 N).biUnion S_pos ∪ (Finset.Icc 1 N).biUnion S_neg,
              (‖Complex.zetaZeroVal i‖)⁻¹ := sum_union_le_of_nonneg hnn
      _ ≤ ∑ i ∈ hfin1.toFinset, (‖Complex.zetaZeroVal i‖)⁻¹ +
            (∑ i ∈ (Finset.Icc 1 N).biUnion S_pos, (‖Complex.zetaZeroVal i‖)⁻¹ +
              ∑ i ∈ (Finset.Icc 1 N).biUnion S_neg, (‖Complex.zetaZeroVal i‖)⁻¹) := by
          gcongr; exact sum_union_le_of_nonneg hnn
      _ ≤ _ := by
          gcongr
          · exact sum_biUnion_le_of_nonneg hnn
          · exact sum_biUnion_le_of_nonneg hnn
  have hmid : ∑ i ∈ hfin1.toFinset, (‖Complex.zetaZeroVal i‖)⁻¹ ≤ K₁ := by
    have h := Finset.sum_le_card_nsmul hfin1.toFinset (fun i ↦ (‖Complex.zetaZeroVal i‖)⁻¹) δ⁻¹
      fun i _ ↦ inv_anti₀ hδ_pos (hδ i)
    simpa [K₁, nsmul_eq_mul] using h
  have hstrip_pos : ∀ k ∈ Finset.Icc 1 N,
      ∑ i ∈ S_pos k, (‖Complex.zetaZeroVal i‖)⁻¹ ≤ C₀ * Real.log (Y + 7) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ i ∈ S_pos k, (‖Complex.zetaZeroVal i‖)⁻¹ ≤ ((k : ℝ))⁻¹ := by
      intro i hi
      simp only [S_pos, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
      refine inv_anti₀ hk_pos ?_
      have h1 : (k : ℝ) ≤ |(Complex.zetaZeroVal i).im| := by
        rw [abs_of_pos (by linarith)]; exact hi.1
      exact h1.trans (Complex.abs_im_le_norm _)
    have hsum := Finset.sum_le_card_nsmul (S_pos k) (fun i ↦ (‖Complex.zetaZeroVal i‖)⁻¹)
      ((k : ℝ))⁻¹ hterm
    rw [nsmul_eq_mul, ← div_eq_mul_inv] at hsum
    have hcnt : ((S_pos k).card : ℝ) ≤ C₀ * Real.log (|(k : ℝ)| + 6) := hC₀ (k : ℝ)
    have hlog : Real.log (|(k : ℝ)| + 6) ≤ Real.log (Y + 7) := by
      rw [abs_of_pos hk_pos]
      refine Real.log_le_log (by positivity) ?_
      have : (k : ℝ) ≤ Y := (Nat.cast_le.mpr hkN).trans hN_le_Y
      linarith
    exact hsum.trans (div_le_div_of_nonneg_right
      (hcnt.trans (mul_le_mul_of_nonneg_left hlog hC₀_pos.le)) hk_pos.le)
  have hstrip_neg : ∀ k ∈ Finset.Icc 1 N,
      ∑ i ∈ S_neg k, (‖Complex.zetaZeroVal i‖)⁻¹ ≤ C₀ * Real.log (Y + 7) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ i ∈ S_neg k, (‖Complex.zetaZeroVal i‖)⁻¹ ≤ ((k : ℝ))⁻¹ := by
      intro i hi
      simp only [S_neg, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
      refine inv_anti₀ hk_pos ?_
      have h1 : (k : ℝ) ≤ |(Complex.zetaZeroVal i).im| := by
        rw [abs_of_neg (by linarith)]; linarith
      exact h1.trans (Complex.abs_im_le_norm _)
    have hsum := Finset.sum_le_card_nsmul (S_neg k) (fun i ↦ (‖Complex.zetaZeroVal i‖)⁻¹)
      ((k : ℝ))⁻¹ hterm
    rw [nsmul_eq_mul, ← div_eq_mul_inv] at hsum
    have hcnt : ((S_neg k).card : ℝ) ≤ C₀ * Real.log (|-((k : ℝ) + 1)| + 6) := hC₀ (-((k : ℝ) + 1))
    have hlog : Real.log (|-((k : ℝ) + 1)| + 6) ≤ Real.log (Y + 7) := by
      rw [abs_neg, abs_of_pos (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : (k : ℝ) ≤ Y := (Nat.cast_le.mpr hkN).trans hN_le_Y
      linarith
    exact hsum.trans (div_le_div_of_nonneg_right
      (hcnt.trans (mul_le_mul_of_nonneg_left hlog hC₀_pos.le)) hk_pos.le)
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log Y := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have hrec : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ n ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < n + 1)) with rfl | hn
          · simp
          · have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
                Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
              have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              rw [← Real.log_div hn1_pos.ne' hn_pos.ne', ← neg_le_neg_iff, ← Real.log_inv, inv_div]
              have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
              have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -1 / ((n + 1 : ℕ) : ℝ) := by
                push_cast; field_simp [hn1_pos.ne']; ring
              rw [hsub] at h
              have hneg_eq : -1 / ((n + 1 : ℕ) : ℝ) = -(1 / ((n + 1 : ℕ) : ℝ)) := by ring
              linarith
            linarith [ih (by omega)]
      exact hrec N (by omega)
    linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega)) hN_le_Y]
  have hsum_pos : ∑ k ∈ Finset.Icc 1 N, ∑ i ∈ S_pos k, (‖Complex.zetaZeroVal i‖)⁻¹ ≤
      C₀ * Real.log (Y + 7) * (1 + Real.log Y) := by
    calc ∑ k ∈ Finset.Icc 1 N, ∑ i ∈ S_pos k, (‖Complex.zetaZeroVal i‖)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 N, C₀ * Real.log (Y + 7) / (k : ℝ) :=
          Finset.sum_le_sum hstrip_pos
      _ = C₀ * Real.log (Y + 7) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; congr 1; ext k; ring
      _ ≤ C₀ * Real.log (Y + 7) * (1 + Real.log Y) :=
          mul_le_mul_of_nonneg_left hharm (mul_nonneg hC₀_pos.le (Real.log_nonneg (by linarith)))
  have hsum_neg : ∑ k ∈ Finset.Icc 1 N, ∑ i ∈ S_neg k, (‖Complex.zetaZeroVal i‖)⁻¹ ≤
      C₀ * Real.log (Y + 7) * (1 + Real.log Y) := by
    calc ∑ k ∈ Finset.Icc 1 N, ∑ i ∈ S_neg k, (‖Complex.zetaZeroVal i‖)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 N, C₀ * Real.log (Y + 7) / (k : ℝ) :=
          Finset.sum_le_sum hstrip_neg
      _ = C₀ * Real.log (Y + 7) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; congr 1; ext k; ring
      _ ≤ C₀ * Real.log (Y + 7) * (1 + Real.log Y) :=
          mul_le_mul_of_nonneg_left hharm (mul_nonneg hC₀_pos.le (Real.log_nonneg (by linarith)))
  have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hlogY7 : Real.log (Y + 7) ≤ 5 * Real.log Y := by
    have hpow : Y + 7 ≤ Y ^ (5 : ℕ) := by
      have hY2 : 4 ≤ Y ^ 2 := by nlinarith
      have hY3 : 8 ≤ Y ^ 3 := by nlinarith
      have hY4 : 16 ≤ Y ^ 4 := by nlinarith
      nlinarith
    have h1 := Real.log_le_log (by linarith) hpow
    rwa [Real.log_pow] at h1
  have h1logY : 1 + Real.log Y ≤ 4 * Real.log Y := by
    have : (1 : ℝ) ≤ 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  have hcomb : 2 * (C₀ * Real.log (Y + 7) * (1 + Real.log Y)) ≤ 40 * C₀ * (Real.log Y) ^ 2 := by
    have h1 : Real.log (Y + 7) * (1 + Real.log Y) ≤ (5 * Real.log Y) * (4 * Real.log Y) :=
      mul_le_mul hlogY7 h1logY (by linarith) (by linarith)
    nlinarith
  have hK1_le : K₁ ≤ (K₁ / (Real.log 2) ^ 2) * (Real.log Y) ^ 2 := by
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log Y) ^ 2 := by nlinarith
    have hpos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2
    have hK1_nn : 0 ≤ K₁ := by positivity
    calc K₁ = (K₁ / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [hpos.ne']
      _ ≤ (K₁ / (Real.log 2) ^ 2) * (Real.log Y) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hK1_nn hpos.le)
  have hC_ge : K₁ / (Real.log 2) ^ 2 + 40 * C₀ ≤ C := by
    simp only [C]
    have hlog2_lt : (Real.log 2) ^ 2 < 1 := by
      have := Real.log_two_lt_d9
      nlinarith
    have h40 : 40 * C₀ ≤ 40 * C₀ / (Real.log 2) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hlog2)).mpr (by nlinarith)
    have hdiv : (K₁ + 40 * C₀) / (Real.log 2) ^ 2 =
        K₁ / (Real.log 2) ^ 2 + 40 * C₀ / (Real.log 2) ^ 2 := add_div _ _ _
    linarith
  calc ∑ i ∈ FY, (‖Complex.zetaZeroVal i‖)⁻¹
      ≤ K₁ + 2 * (C₀ * Real.log (Y + 7) * (1 + Real.log Y)) := by linarith
    _ ≤ (K₁ / (Real.log 2) ^ 2) * (Real.log Y) ^ 2 + 40 * C₀ * (Real.log Y) ^ 2 := by linarith
    _ = (K₁ / (Real.log 2) ^ 2 + 40 * C₀) * (Real.log Y) ^ 2 := by ring
    _ ≤ C * (Real.log Y) ^ 2 :=
        mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)

/-- Helper: tail sum `∑' i, 1_{Y < |Im ρ|} ‖ρ‖⁻²` is `O(log Y / Y)` for `Y ≥ 2`. -/
private lemma exists_tsum_inv_norm_sq_gt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
      ∑' i : Complex.ZetaZeroIdx,
        (if Y < |(Complex.zetaZeroVal i).im| then (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ else 0) ≤
        C * Real.log Y / Y := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_zeroCount_strip_unit_le
  have hstrip_tail : ∀ Y : ℝ, 2 ≤ Y → ∀ m : ℕ,
      ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (Y + m) (Y + m + 1)).toFinset,
        (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ ≤
        C₀ * Real.log (Y + m + 6) / (Y + m) ^ 2 := by
    intro Y hY m
    have hYm_pos : 0 < Y + m := by positivity
    have hterm : ∀ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (Y + m) (Y + m + 1)).toFinset,
        (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ ≤ ((Y + m) ^ 2)⁻¹ := by
      intro i hi
      simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
      refine inv_anti₀ (sq_pos_of_pos hYm_pos) ?_
      have h1 : Y + m ≤ ‖Complex.zetaZeroVal i‖ :=
        (by rw [abs_of_pos (by linarith)]; exact hi.1 : Y + m ≤ |(Complex.zetaZeroVal i).im|).trans
          (Complex.abs_im_le_norm _)
      nlinarith
    have hsum := Finset.sum_le_card_nsmul _ _ ((Y + m) ^ 2)⁻¹ hterm
    rw [nsmul_eq_mul, ← div_eq_mul_inv] at hsum
    have hcnt := hC₀ (Y + m)
    rw [abs_of_pos hYm_pos] at hcnt
    exact hsum.trans (div_le_div_of_nonneg_right hcnt (sq_nonneg _))
  have hstrip_tail_neg : ∀ Y : ℝ, 2 ≤ Y → ∀ m : ℕ,
      ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-(Y + m + 1)) (-(Y + m + 1) + 1)).toFinset,
        (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ ≤
        C₀ * Real.log (Y + m + 7) / (Y + m) ^ 2 := by
    intro Y hY m
    have hYm_pos : 0 < Y + m := by positivity
    have hterm : ∀ i ∈
        (Complex.finite_zetaZeroIdx_im_mem_Icc (-(Y + m + 1)) (-(Y + m + 1) + 1)).toFinset,
        (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ ≤ ((Y + m) ^ 2)⁻¹ := by
      intro i hi
      simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
      refine inv_anti₀ (sq_pos_of_pos hYm_pos) ?_
      have h1 : Y + m ≤ ‖Complex.zetaZeroVal i‖ :=
        (by rw [abs_of_neg (by linarith)]; linarith : Y + m ≤ |(Complex.zetaZeroVal i).im|).trans
          (Complex.abs_im_le_norm _)
      nlinarith
    have hsum := Finset.sum_le_card_nsmul _ _ ((Y + m) ^ 2)⁻¹ hterm
    rw [nsmul_eq_mul, ← div_eq_mul_inv] at hsum
    have hcnt := hC₀ (-(Y + m + 1))
    rw [abs_neg, abs_of_pos (by positivity)] at hcnt
    have hlog_eq : Y + m + 1 + 6 = Y + m + 7 := by ring
    rw [hlog_eq] at hcnt
    exact hsum.trans (div_le_div_of_nonneg_right hcnt (sq_nonneg _))
  have htail_series : ∀ Y : ℝ, 2 ≤ Y → ∀ M : ℕ,
      ∑ m ∈ Finset.range M, Real.log (Y + m + 7) / (Y + m) ^ 2 ≤ 20 * Real.log Y / Y := by
    intro Y hY M
    have hY_pos : 0 < Y := by linarith
    have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hstep : ∀ m : ℕ, 1 ≤ m →
        Real.log (Y + m) / (Y + m) ^ 2 ≤
          (Real.log (Y + (m - 1 : ℕ)) + 1) / (Y + (m - 1 : ℕ)) -
            (Real.log (Y + m) + 1) / (Y + m) := by
      intro m hm
      set a : ℝ := Y + (m - 1 : ℕ)
      set b : ℝ := Y + m
      have hab : b = a + 1 := by
        simp only [a, b]
        have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm).symm
        linarith
      have ha2 : 2 ≤ a := by simp only [a]; linarith
      have hb2 : 2 ≤ b := by linarith
      have hint : ∫ t in a..b, Real.log t / t ^ 2 =
          (Real.log a + 1) / a - (Real.log b + 1) / b := by
        have hderiv : ∀ t ∈ Set.uIcc a b,
            HasDerivAt (fun s : ℝ ↦ -(Real.log s + 1) / s) (Real.log t / t ^ 2) t := by
          intro t ht
          have ht_pos : 0 < t := by
            rw [Set.uIcc_of_le (by linarith : a ≤ b)] at ht; linarith [ht.1]
          have h1 : HasDerivAt (fun s : ℝ ↦ -(Real.log s + 1)) (-t⁻¹) t :=
            ((Real.hasDerivAt_log ht_pos.ne').add_const 1).neg
          have h2 := h1.fun_div (hasDerivAt_id' t) ht_pos.ne'
          convert h2 using 1
          field_simp [ht_pos.ne']
          ring
        have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t / t ^ 2) (Set.uIcc a b) := by
          intro t ht
          have ht_pos : 0 < t := by
            rw [Set.uIcc_of_le (by linarith : a ≤ b)] at ht; linarith [ht.1]
          exact ((Real.continuousAt_log ht_pos.ne').div
            (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.intervalIntegrable)
        rw [hftc]; ring
      rw [← hint]
      have hmono : ∀ t ∈ Set.Icc a b, Real.log b / b ^ 2 ≤ Real.log t / t ^ 2 := by
        intro t ht
        have ht2 : 2 ≤ t := by linarith [ht.1]
        have hanti : AntitoneOn (fun s : ℝ ↦ Real.log s / s ^ 2) (Set.Ici 2) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
          · intro s hs
            have hs_pos : 0 < s := by linarith [Set.mem_Ici.mp hs]
            exact ((Real.continuousAt_log hs_pos.ne').div (continuousAt_id.pow 2)
              (pow_ne_zero 2 hs_pos.ne')).continuousWithinAt
          · intro s hs
            have hs2 : 2 ≤ s := interior_subset hs
            have hs_pos : 0 < s := by linarith
            exact ((Real.hasDerivAt_log hs_pos.ne').fun_div ((hasDerivAt_id' s).fun_pow 2)
              (pow_ne_zero 2 hs_pos.ne')).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs2 : 2 ≤ s := interior_subset hs
            have hs_pos : 0 < s := by linarith
            have hd : HasDerivAt (fun u : ℝ ↦ Real.log u / u ^ 2)
                ((1 - 2 * Real.log s) / s ^ 3) s := by
              have h := (Real.hasDerivAt_log hs_pos.ne').fun_div ((hasDerivAt_id' s).fun_pow 2)
                (pow_ne_zero 2 hs_pos.ne')
              convert h using 1
              simp only [Nat.cast_ofNat, mul_one]
              field_simp [hs_pos.ne']; ring
            rw [hd.deriv]
            have hlog2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hlogs : 1 / 2 < Real.log s := hlog2.trans_le (Real.log_le_log two_pos hs2)
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        exact hanti (Set.mem_Ici.mpr ht2) (Set.mem_Ici.mpr hb2) ht.2
      have hconst : Real.log b / b ^ 2 = ∫ _ in a..b, Real.log b / b ^ 2 := by
        simp [hab]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ hmono
      have hcont : ContinuousOn (fun t : ℝ ↦ Real.log t / t ^ 2) (Set.uIcc a b) := by
        intro t ht
        have ht_pos : 0 < t := by
          rw [Set.uIcc_of_le (by linarith : a ≤ b)] at ht; linarith [ht.1]
        exact ((Real.continuousAt_log ht_pos.ne').div
          (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
      exact hcont.intervalIntegrable
    have hlog5 : ∀ m : ℕ, Real.log (Y + m + 7) ≤ 5 * Real.log (Y + m) := by
      intro m
      have hYm2 : 2 ≤ Y + m := by linarith
      have hpow : Y + m + 7 ≤ (Y + m) ^ (5 : ℕ) := by
        have h2 : 4 ≤ (Y + m) ^ 2 := by nlinarith
        have h3 : 8 ≤ (Y + m) ^ 3 := by nlinarith
        have h4 : 16 ≤ (Y + m) ^ 4 := by nlinarith
        nlinarith
      have h1 := Real.log_le_log (by linarith) hpow
      rwa [Real.log_pow] at h1
    have hsum_plain : ∑ m ∈ Finset.range M, Real.log (Y + m) / (Y + m) ^ 2 ≤
        4 * Real.log Y / Y := by
      cases M with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
      | succ K =>
        rw [Finset.sum_range_succ']
        have h0 : Real.log (Y + (0 : ℕ)) / (Y + (0 : ℕ)) ^ 2 ≤ Real.log Y / Y := by
          simp only [Nat.cast_zero, add_zero]
          rw [div_le_div_iff₀ (sq_pos_of_pos hY_pos) hY_pos]
          have hY_sq : Y ≤ Y ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hY_sq hlogY_pos.le
        have htele : ∑ k ∈ Finset.range K, Real.log (Y + (k + 1 : ℕ)) / (Y + (k + 1 : ℕ)) ^ 2 ≤
            (Real.log Y + 1) / Y := by
          have hle : ∑ k ∈ Finset.range K, Real.log (Y + (k + 1 : ℕ)) / (Y + (k + 1 : ℕ)) ^ 2 ≤
              ∑ k ∈ Finset.range K,
                ((Real.log (Y + k) + 1) / (Y + k) -
                  (Real.log (Y + (k + 1 : ℕ)) + 1) / (Y + (k + 1 : ℕ))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            simpa using hstep (k + 1) (Nat.succ_pos k)
          have hsum_sub : ∑ k ∈ Finset.range K,
              ((Real.log (Y + k) + 1) / (Y + k) -
                (Real.log (Y + (k + 1 : ℕ)) + 1) / (Y + (k + 1 : ℕ))) =
              (Real.log (Y + (0 : ℕ)) + 1) / (Y + (0 : ℕ)) -
                (Real.log (Y + (K : ℕ)) + 1) / (Y + (K : ℕ)) := by
            simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (Real.log (Y + k) + 1) / (Y + k)) K
          rw [hsum_sub] at hle
          simp only [Nat.cast_zero, add_zero] at hle
          have hnn : 0 ≤ (Real.log (Y + K) + 1) / (Y + K) := by
            have : 0 ≤ Real.log (Y + K) := Real.log_nonneg (by linarith)
            positivity
          linarith
        have h1_le : 1 ≤ 2 * Real.log Y := by
          have := Real.log_le_log two_pos hY
          linarith [Real.log_two_gt_d9]
        have h2 : (Real.log Y + 1) / Y ≤ 3 * Real.log Y / Y :=
          div_le_div_of_nonneg_right (by linarith) hY_pos.le
        have h4 : Real.log Y / Y + 3 * Real.log Y / Y = 4 * Real.log Y / Y := by ring
        linarith
    calc ∑ m ∈ Finset.range M, Real.log (Y + m + 7) / (Y + m) ^ 2
        ≤ ∑ m ∈ Finset.range M, 5 * (Real.log (Y + m) / (Y + m) ^ 2) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hlog5 m) (sq_nonneg _)
      _ = 5 * ∑ m ∈ Finset.range M, Real.log (Y + m) / (Y + m) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 5 * (4 * Real.log Y / Y) := mul_le_mul_of_nonneg_left hsum_plain (by norm_num)
      _ = 20 * Real.log Y / Y := by ring
  refine ⟨40 * C₀, by positivity, fun Y hY ↦ ?_⟩
  have hsumm : Summable (fun i : Complex.ZetaZeroIdx ↦
      if Y < |(Complex.zetaZeroVal i).im| then (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ else 0) :=
    Complex.summable_zetaZeroVal_inv_norm_sq.of_nonneg_of_le
      (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by
        split_ifs
        · exact le_rfl
        · positivity)
  refine hsumm.tsum_le_of_sum_le fun F ↦ ?_
  let M : ℕ := F.sup (fun i ↦ ⌊|(Complex.zetaZeroVal i).im|⌋₊ + 1)
  let Upos := (Finset.range M).biUnion fun m ↦
    (Complex.finite_zetaZeroIdx_im_mem_Icc (Y + m) (Y + m + 1)).toFinset
  let Uneg := (Finset.range M).biUnion fun m ↦
    (Complex.finite_zetaZeroIdx_im_mem_Icc (-(Y + m + 1)) (-(Y + m + 1) + 1)).toFinset
  have hsub : F.filter (fun i ↦ Y < |(Complex.zetaZeroVal i).im|) ⊆ Upos ∪ Uneg := by
    intro i hi
    obtain ⟨hiF, hgt⟩ := Finset.mem_filter.mp hi
    set t := (Complex.zetaZeroVal i).im
    have hM_gt : ⌊|t|⌋₊ < M :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun j ↦
        ⌊|(Complex.zetaZeroVal j).im|⌋₊ + 1) hiF)
    set m : ℕ := ⌊|t| - Y⌋₊
    have hm_lt : m < M := (Nat.floor_mono (by linarith : |t| - Y ≤ |t|)).trans_lt hM_gt
    have hm_le : (m : ℝ) ≤ |t| - Y := Nat.floor_le (by linarith)
    have hm_gt : |t| - Y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hm_le hm_gt
      apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
      simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg ht0] at hm_le hm_gt
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
      simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
  have hnn : ∀ i : Complex.ZetaZeroIdx, 0 ≤ (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := fun _ ↦ by positivity
  calc ∑ i ∈ F, (if Y < |(Complex.zetaZeroVal i).im| then (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ else 0)
      = ∑ i ∈ F.filter (fun i ↦ Y < |(Complex.zetaZeroVal i).im|),
          (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by rw [Finset.sum_filter]
    _ ≤ ∑ i ∈ Upos ∪ Uneg, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hnn i
    _ ≤ ∑ i ∈ Upos, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ +
          ∑ i ∈ Uneg, (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := sum_union_le_of_nonneg hnn
    _ ≤ (∑ m ∈ Finset.range M,
          ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (Y + m) (Y + m + 1)).toFinset,
            (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) +
        (∑ m ∈ Finset.range M,
          ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-(Y + m + 1)) (-(Y + m + 1) + 1)).toFinset,
            (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹) :=
        add_le_add (sum_biUnion_le_of_nonneg hnn) (sum_biUnion_le_of_nonneg hnn)
    _ ≤ (∑ m ∈ Finset.range M, C₀ * Real.log (Y + m + 7) / (Y + m) ^ 2) +
        (∑ m ∈ Finset.range M, C₀ * Real.log (Y + m + 7) / (Y + m) ^ 2) := by
        refine add_le_add (Finset.sum_le_sum fun m _ ↦ ?_) (Finset.sum_le_sum fun m _ ↦ ?_)
        · refine (hstrip_tail Y hY m).trans ?_
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC₀_pos.le)
            (sq_nonneg _)
        · exact hstrip_tail_neg Y hY m
    _ = 2 * C₀ * ∑ m ∈ Finset.range M, Real.log (Y + m + 7) / (Y + m) ^ 2 := by
        rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ ≤ 2 * C₀ * (20 * Real.log Y / Y) :=
        mul_le_mul_of_nonneg_left (htail_series Y hY M) (by positivity)
    _ = 40 * C₀ * Real.log Y / Y := by ring

/-- Under `RiemannHypothesis`, Chebyshev's `ψ(x)` satisfies `|ψ(x) - x| ≤ C √x (log x)²` for all
`x ≥ 2`. Derived from `chebyshev_psi1_explicit_formula` by monotonicity of `ψ` on `[x - h, x + h]`
with step `h = √x`. -/
theorem abs_psi_sub_id_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_sum_inv_im_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_tsum_inv_norm_sq_gt_le
  let C_big : ℝ := 1 + 2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2
  let C_small : ℝ := (Real.log 4 * 16 + 16) / (Real.sqrt 2 * (Real.log 2) ^ 2)
  let C : ℝ := max C_big C_small + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  by_cases hx16 : 16 ≤ x
  · have hx_pos : 0 < x := by linarith
    set h : ℝ := Real.sqrt x
    have hh_ge4 : 4 ≤ h := by
      have h16 : Real.sqrt 16 = 4 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [← h16]; exact Real.sqrt_le_sqrt hx16
    have hh_pos : 0 < h := by linarith
    have hh_sq : h ^ 2 = x := Real.sq_sqrt hx_pos.le
    have hh_le_half : h ≤ x / 2 := by nlinarith
    have hdiff_bound : ∀ a b : ℝ, 2 ≤ a → b - a = h → b ≤ 2 * x →
        |((∫ t in (0 : ℝ)..b, Chebyshev.psi t) - (∫ t in (0 : ℝ)..a, Chebyshev.psi t)) / h -
          (a + b) / 2| ≤ (2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) *
            h * (Real.log x) ^ 2 := by
      intro a b ha hba hb2x
      have ha_pos : 0 < a := by linarith
      have hb_ge2 : 2 ≤ b := by linarith
      have hb_pos : 0 < b := by linarith
      rw [chebyshev_psi1_explicit_formula (by linarith : 1 < b),
        chebyshev_psi1_explicit_formula (by linarith : 1 < a)]
      let f_zero (i : Complex.ZetaZeroIdx) : ℂ :=
        ((b : ℂ) ^ (Complex.zetaZeroVal i + 1) - (a : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))
      have hf_eq : (∑' i : Complex.ZetaZeroIdx,
            ((b : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) -
          (∑' i : Complex.ZetaZeroIdx,
            ((a : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))) =
          ∑' i : Complex.ZetaZeroIdx, f_zero i := by
        rw [← (summable_psi1_zeroTerm hb_pos).tsum_sub (summable_psi1_zeroTerm ha_pos)]
        congr 1; ext i; simp only [f_zero, sub_div]
      have hf_summ : Summable f_zero := by
        have := (summable_psi1_zeroTerm hb_pos).sub (summable_psi1_zeroTerm ha_pos)
        convert this using 1; ext i; simp [f_zero, sub_div]
      let F := (Complex.finite_zetaZeroIdx_im_mem_Icc (-h) h).toFinset
      have hterm_small : ∀ i ∈ F,
          ‖f_zero i‖ ≤ 2 * h * Real.sqrt x * (‖Complex.zetaZeroVal i‖)⁻¹ := by
        intro i _
        have hre : (Complex.zetaZeroVal i).re = 1 / 2 :=
          Complex.zetaZeroVal_re_eq_half_of_rh hRH i
        have hftc : (b : ℂ) ^ (Complex.zetaZeroVal i + 1) - (a : ℂ) ^ (Complex.zetaZeroVal i + 1) =
            (Complex.zetaZeroVal i + 1) * ∫ t in a..b, (t : ℂ) ^ Complex.zetaZeroVal i := by
          have hderiv : ∀ t ∈ Set.uIcc a b,
              HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (Complex.zetaZeroVal i + 1))
                ((Complex.zetaZeroVal i + 1) * (t : ℂ) ^ Complex.zetaZeroVal i) t := by
            intro t ht
            have ht_pos : 0 < t := by
              rw [Set.uIcc_of_le (by linarith : a ≤ b)] at ht; linarith [ht.1]
            have hc : HasDerivAt (fun z : ℂ ↦ z ^ (Complex.zetaZeroVal i + 1))
                ((Complex.zetaZeroVal i + 1) * (t : ℂ) ^ (Complex.zetaZeroVal i + 1 - 1) * 1)
                (t : ℂ) :=
              (hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [ht_pos]))
            have hr := hc.comp_ofReal
            simpa [add_sub_cancel_right] using hr
          have hcont : ContinuousOn
              (fun t : ℝ ↦ (t : ℂ) ^ Complex.zetaZeroVal i) (Set.uIcc a b) := by
            intro t ht
            have ht_pos : 0 < t := by
              rw [Set.uIcc_of_le (by linarith : a ≤ b)] at ht; linarith [ht.1]
            exact (Complex.continuousAt_ofReal_cpow_const t _
              (Or.inr ht_pos.ne')).continuousWithinAt
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont.intervalIntegrable.const_mul _)
          rw [intervalIntegral.integral_const_mul] at this
          exact this.symm
        have hcancel : f_zero i =
            (∫ t in a..b, (t : ℂ) ^ Complex.zetaZeroVal i) / Complex.zetaZeroVal i := by
          simp only [f_zero, hftc]
          have h1 : Complex.zetaZeroVal i + 1 ≠ 0 := zetaZeroVal_add_one_ne_zero i
          field_simp [h1, Complex.zetaZeroVal_ne_zero i]
        rw [hcancel, norm_div]
        have hint_le : ‖∫ t in a..b, (t : ℂ) ^ Complex.zetaZeroVal i‖ ≤
            (2 * Real.sqrt x) * (b - a) := by
          have habs : |b - a| = b - a := abs_of_pos (by linarith)
          rw [← habs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
          intro t ht
          rw [Set.uIoc_of_le (by linarith : a ≤ b)] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre, ← Real.sqrt_eq_rpow]
          have hle1 : Real.sqrt t ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (ht.2.trans hb2x)
          have hle2 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
            rw [Real.sqrt_mul two_pos.le]
            have : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg x]
          exact hle1.trans hle2
        rw [hba] at hint_le
        rw [div_eq_mul_inv]
        have h1 : 2 * Real.sqrt x * h = 2 * h * Real.sqrt x := by ring
        rw [h1] at hint_le
        exact mul_le_mul_of_nonneg_right hint_le (inv_nonneg.mpr (norm_nonneg _))
      have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
        have : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos,
            Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [this]
        have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hterm_large : ∀ i : Complex.ZetaZeroIdx, i ∉ F →
          ‖f_zero i‖ ≤ 6 * x ^ ((3 : ℝ) / 2) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ := by
        intro i _
        have hre : (Complex.zetaZeroVal i).re = 1 / 2 :=
          Complex.zetaZeroVal_re_eq_half_of_rh hRH i
        have hnorm_b : ‖(b : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ ≤ 3 * x ^ ((3 : ℝ) / 2) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
          simp only [Complex.add_re, Complex.one_re, hre]
          have : (1 / 2 : ℝ) + 1 = (3 : ℝ) / 2 := by norm_num
          rw [this]
          have h1 : b ^ ((3 : ℝ) / 2) ≤ (2 * x) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow hb_pos.le hb2x (by norm_num)
          rw [Real.mul_rpow two_pos.le hx_pos.le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hx_pos.le _))
        have hnorm_a : ‖(a : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ ≤ 3 * x ^ ((3 : ℝ) / 2) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
          simp only [Complex.add_re, Complex.one_re, hre]
          have : (1 / 2 : ℝ) + 1 = (3 : ℝ) / 2 := by norm_num
          rw [this]
          have h1 : a ^ ((3 : ℝ) / 2) ≤ (2 * x) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow ha_pos.le (by linarith) (by norm_num)
          rw [Real.mul_rpow two_pos.le hx_pos.le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hx_pos.le _))
        have hnum : ‖(b : ℂ) ^ (Complex.zetaZeroVal i + 1) -
            (a : ℂ) ^ (Complex.zetaZeroVal i + 1)‖ ≤ 6 * x ^ ((3 : ℝ) / 2) :=
          (norm_sub_le _ _).trans (by linarith)
        change ‖((b : ℂ) ^ (Complex.zetaZeroVal i + 1) - (a : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
            (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))‖ ≤ _
        rw [norm_div, div_eq_mul_inv]
        exact mul_le_mul hnum (inv_norm_zetaZeroVal_mul_add_one_le i)
          (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      have htsum_zero : ‖∑' i : Complex.ZetaZeroIdx, f_zero i‖ ≤
          (2 * C₁ + 6 * C₂) * h ^ 2 * (Real.log x) ^ 2 := by
        have hsumm2 : Summable (fun i : Complex.ZetaZeroIdx ↦
            if i ∈ F then (0 : ℂ) else f_zero i) :=
          Summable.of_norm_bounded (g := fun i ↦ ‖f_zero i‖) hf_summ.norm fun i ↦ by
            split_ifs <;> simp
        have hsplit_tsum : ∑' i : Complex.ZetaZeroIdx, f_zero i =
            (∑ i ∈ F, f_zero i) +
              ∑' i : Complex.ZetaZeroIdx, if i ∈ F then (0 : ℂ) else f_zero i := by
          have h1 : Summable (fun i : Complex.ZetaZeroIdx ↦ if i ∈ F then f_zero i else 0) :=
            summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
          have hsum_eq : ∑ i ∈ F, f_zero i =
              ∑' i : Complex.ZetaZeroIdx, if i ∈ F then f_zero i else 0 := by
            rw [tsum_eq_sum (s := F) fun i hi ↦ by simp [hi]]
            exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          rw [hsum_eq, ← h1.tsum_add hsumm2]
          congr 1; ext i; split_ifs <;> simp
        rw [hsplit_tsum]
        have hpart1 : ‖∑ i ∈ F, f_zero i‖ ≤ 2 * C₁ * h ^ 2 * (Real.log x) ^ 2 := by
          have h1 := (norm_sum_le F f_zero).trans (Finset.sum_le_sum hterm_small)
          rw [← Finset.mul_sum] at h1
          have h2 := hC₁ h (by linarith)
          have hlogh : Real.log h ≤ Real.log x := Real.log_le_log hh_pos (by linarith)
          have hlogh_sq : (Real.log h) ^ 2 ≤ (Real.log x) ^ 2 := by
            nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ h)]
          have h3 : ∑ i ∈ F, (‖Complex.zetaZeroVal i‖)⁻¹ ≤ C₁ * (Real.log x) ^ 2 :=
            h2.trans (mul_le_mul_of_nonneg_left hlogh_sq hC₁_pos.le)
          have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          have : 2 * h * Real.sqrt x * (C₁ * (Real.log x) ^ 2) =
              2 * C₁ * h ^ 2 * (Real.log x) ^ 2 := by
            change 2 * h * h * (C₁ * (Real.log x) ^ 2) = _
            ring
          linarith
        have hpart2 : ‖∑' i : Complex.ZetaZeroIdx, if i ∈ F then (0 : ℂ) else f_zero i‖ ≤
            6 * C₂ * h ^ 2 * (Real.log x) ^ 2 := by
          have h1 := norm_tsum_le_tsum_norm hsumm2.norm
          have hbound_i : ∀ i : Complex.ZetaZeroIdx,
              ‖if i ∈ F then (0 : ℂ) else f_zero i‖ ≤
                6 * x ^ ((3 : ℝ) / 2) *
                  (if h < |(Complex.zetaZeroVal i).im| then
                    (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ else 0) := by
            intro i
            by_cases hi : i ∈ F
            · simp only [hi, ↓reduceIte, norm_zero]
              split_ifs <;> positivity
            · have hgt : h < |(Complex.zetaZeroVal i).im| := by
                have hnot : ¬ (Complex.zetaZeroVal i).im ∈ Set.Icc (-h) h := by
                  simpa [F] using hi
                simp only [Set.mem_Icc, not_and_or, not_le] at hnot
                rcases hnot with h1 | h1
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              simp only [hi, ↓reduceIte, hgt]
              exact hterm_large i hi
          have hsumm_rhs : Summable (fun i : Complex.ZetaZeroIdx ↦
              6 * x ^ ((3 : ℝ) / 2) *
                (if h < |(Complex.zetaZeroVal i).im| then
                  (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ else 0)) :=
            (Complex.summable_zetaZeroVal_inv_norm_sq.of_nonneg_of_le
              (fun _ ↦ by split_ifs <;> positivity)
              (fun _ ↦ by
                split_ifs
                · exact le_rfl
                · positivity)).mul_left _
          have h2 := h1.trans (hsumm2.norm.tsum_le_tsum hbound_i hsumm_rhs)
          rw [tsum_mul_left] at h2
          have h3 := hC₂ h (by linarith)
          have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          have hxrpow : x ^ ((3 : ℝ) / 2) = h ^ 3 := by
            have hh_eq : h = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
            rw [hh_eq, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
            congr 1; norm_num
          have hlogh : Real.log h ≤ (Real.log x) ^ 2 := by
            have hl1 : Real.log h ≤ Real.log x := Real.log_le_log hh_pos (by linarith)
            have hl2 : 1 ≤ Real.log x := by
              have : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
              have := Real.log_le_log (Real.exp_pos 1) (this.trans hx16)
              rwa [Real.log_exp] at this
            nlinarith
          rw [hxrpow] at h4
          have h5 : 6 * h ^ 3 * (C₂ * Real.log h / h) = 6 * C₂ * h ^ 2 * Real.log h := by
            field_simp [hh_pos.ne']
          rw [h5] at h4
          exact h4.trans (mul_le_mul_of_nonneg_left hlogh (by positivity))
        exact (norm_add_le _ _).trans (by linarith)
      have htriv_b :
          |1 / 2 * Real.log ((b + 1) / (b - 1)) + b / 2 * Real.log (1 - b⁻¹ ^ 2)| ≤ 1 := by
        have := abs_trivialZeroTerm_le hb_ge2
        have : 2 / b ≤ 1 := by rw [div_le_one hb_pos]; linarith
        linarith
      have htriv_a :
          |1 / 2 * Real.log ((a + 1) / (a - 1)) + a / 2 * Real.log (1 - a⁻¹ ^ 2)| ≤ 1 := by
        have := abs_trivialZeroTerm_le ha
        have : 2 / a ≤ 1 := by rw [div_le_one ha_pos]; linarith
        linarith
      have hzero_re : |((∑' i : Complex.ZetaZeroIdx,
            ((b : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
          (∑' i : Complex.ZetaZeroIdx,
            ((a : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re)| ≤
          (2 * C₁ + 6 * C₂) * h ^ 2 * (Real.log x) ^ 2 := by
        have hEq : (∑' i : Complex.ZetaZeroIdx,
              ((b : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
                (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
            (∑' i : Complex.ZetaZeroIdx,
              ((a : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
                (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re =
            (∑' i : Complex.ZetaZeroIdx, f_zero i).re := by
          rw [← Complex.sub_re, hf_eq]
        rw [hEq]
        exact (Complex.abs_re_le_norm _).trans htsum_zero
      have hdiv_zero : |((∑' i : Complex.ZetaZeroIdx,
            ((b : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re -
          (∑' i : Complex.ZetaZeroIdx,
            ((a : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
              (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re)| / h ≤
          (2 * C₁ + 6 * C₂) * h * (Real.log x) ^ 2 := by
        rw [div_le_iff₀ hh_pos]
        linarith
      have hrem_lin : Real.log (2 * Real.pi) + 2 / h ≤
          ((Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) * h * (Real.log x) ^ 2 := by
        have h2h : 2 / h ≤ 2 := by rw [div_le_iff₀ hh_pos]; linarith
        have hlogx_sq : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 := by
          have := Real.log_le_log two_pos hx
          nlinarith
        have h1 : Real.log (2 * Real.pi) + 2 ≤
            ((Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by
          have hpos := sq_pos_of_pos hlog2_pos
          calc Real.log (2 * Real.pi) + 2
              = ((Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by
                field_simp [hpos.ne']
            _ ≤ ((Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) * (Real.log x) ^ 2 :=
                mul_le_mul_of_nonneg_left hlogx_sq (by positivity)
        have h2 : ((Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) * (Real.log x) ^ 2 ≤
            ((Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) * h * (Real.log x) ^ 2 := by
          have hnn : 0 ≤ (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2 := by positivity
          nlinarith [sq_nonneg (Real.log x)]
        linarith
      set Zb := (∑' i : Complex.ZetaZeroIdx,
        ((b : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re
      set Za := (∑' i : Complex.ZetaZeroIdx,
        ((a : ℂ) ^ (Complex.zetaZeroVal i + 1)) /
          (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))).re
      set Tb := 1 / 2 * Real.log ((b + 1) / (b - 1)) + b / 2 * Real.log (1 - b⁻¹ ^ 2)
      set Ta := 1 / 2 * Real.log ((a + 1) / (a - 1)) + a / 2 * Real.log (1 - a⁻¹ ^ 2)
      have halg : (b ^ 2 / 2 - Zb - b * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
          Tb - (a ^ 2 / 2 - Za - a * Real.log (2 * Real.pi) + (logDeriv riemannZeta (-1)).re -
          Ta)) / h - (a + b) / 2 =
          -(Zb - Za) / h - Real.log (2 * Real.pi) - (Tb - Ta) / h := by
        have hba_eq : b = a + h := by linarith
        rw [hba_eq]
        field_simp [hh_pos.ne']
        ring
      rw [halg]
      have htri1 : |-(Zb - Za) / h - Real.log (2 * Real.pi) - (Tb - Ta) / h| ≤
          |Zb - Za| / h + Real.log (2 * Real.pi) + (|Tb| + |Ta|) / h := by
        have h1 := abs_sub (-(Zb - Za) / h - Real.log (2 * Real.pi)) ((Tb - Ta) / h)
        have h2 := abs_sub (-(Zb - Za) / h) (Real.log (2 * Real.pi))
        rw [abs_div, abs_neg, abs_of_pos hh_pos, abs_of_pos hlog2pi_pos] at h2
        rw [abs_div, abs_of_pos hh_pos] at h1
        have h3 : |Tb - Ta| / h ≤ (|Tb| + |Ta|) / h :=
          div_le_div_of_nonneg_right (abs_sub Tb Ta) hh_pos.le
        linarith
      have hT : (|Tb| + |Ta|) / h ≤ 2 / h :=
        div_le_div_of_nonneg_right (by linarith) hh_pos.le
      linarith
    have hupper : Chebyshev.psi x ≤
        ((∫ t in (0 : ℝ)..(x + h), Chebyshev.psi t) -
          (∫ t in (0 : ℝ)..x, Chebyshev.psi t)) / h := by
      rw [le_div_iff₀ hh_pos]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psi 0 x) (intervalIntegrable_psi x (x + h))
      have hdiff_eq : (∫ t in (0 : ℝ)..(x + h), Chebyshev.psi t) -
          (∫ t in (0 : ℝ)..x, Chebyshev.psi t) = ∫ t in x..(x + h), Chebyshev.psi t := by
        linarith
      rw [hdiff_eq]
      have hconst : Chebyshev.psi x * h = ∫ _ in x..(x + h), Chebyshev.psi x := by
        simp [mul_comm]
      rw [hconst]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (intervalIntegrable_psi x (x + h)) fun t ht ↦ Chebyshev.psi_mono ht.1
    have hlower : ((∫ t in (0 : ℝ)..x, Chebyshev.psi t) -
          (∫ t in (0 : ℝ)..(x - h), Chebyshev.psi t)) / h ≤ Chebyshev.psi x := by
      rw [div_le_iff₀ hh_pos]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psi 0 (x - h)) (intervalIntegrable_psi (x - h) x)
      have hdiff_eq : (∫ t in (0 : ℝ)..x, Chebyshev.psi t) -
          (∫ t in (0 : ℝ)..(x - h), Chebyshev.psi t) = ∫ t in (x - h)..x, Chebyshev.psi t := by
        linarith
      rw [hdiff_eq]
      have hconst : Chebyshev.psi x * h = ∫ _ in (x - h)..x, Chebyshev.psi x := by
        simp [mul_comm]
      rw [hconst]
      exact intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_psi (x - h) x)
        intervalIntegrable_const fun t ht ↦ Chebyshev.psi_mono ht.2
    have hbd_hi := hdiff_bound x (x + h) hx (by ring) (by linarith)
    have hbd_lo := hdiff_bound (x - h) x (by linarith) (by ring) (by linarith)
    have hlogx_ge1 : 1 ≤ (Real.log x) ^ 2 := by
      have h1 : 1 ≤ Real.log x := by
        have : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) (this.trans hx16)
        rwa [Real.log_exp] at this
      nlinarith
    have hh2_le : h / 2 ≤ h * (Real.log x) ^ 2 := by nlinarith
    have hC_ge : C_big ≤ C := (le_max_left _ _).trans (by linarith)
    have hmid_hi : (x + (x + h)) / 2 = x + h / 2 := by ring
    have hmid_lo : ((x - h) + x) / 2 = x - h / 2 := by ring
    rw [hmid_hi] at hbd_hi
    rw [hmid_lo] at hbd_lo
    rw [abs_le]
    constructor
    · have h1 := (abs_le.mp hbd_lo).1
      have h2 : -((1 + (2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2)) *
          h * (Real.log x) ^ 2) ≤ Chebyshev.psi x - x := by linarith
      have h3 : (1 + (2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2)) *
          h * (Real.log x) ^ 2 ≤ C * h * (Real.log x) ^ 2 := by
        have : 1 + (2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) = C_big := by
          simp only [C_big]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hh_pos.le) (sq_nonneg _)
      linarith
    · have h1 := (abs_le.mp hbd_hi).2
      have h2 : Chebyshev.psi x - x ≤
          (1 + (2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2)) *
            h * (Real.log x) ^ 2 := by linarith
      have h3 : (1 + (2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2)) *
          h * (Real.log x) ^ 2 ≤ C * h * (Real.log x) ^ 2 := by
        have : 1 + (2 * C₁ + 6 * C₂ + (Real.log (2 * Real.pi) + 2) / (Real.log 2) ^ 2) = C_big := by
          simp only [C_big]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hh_pos.le) (sq_nonneg _)
      linarith
  · push Not at hx16
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi16 : Chebyshev.psi x ≤ 16 * Real.log 4 := by
      have h1 : Chebyshev.psi x ≤ Chebyshev.psi (16 : ℕ) := by
        simpa using Chebyshev.psi_mono hx16.le
      have h3 : Chebyshev.psi (16 : ℕ) ≤ (Nat.primeCounting 16 : ℝ) * Real.log 16 :=
        Chebyshev.psi_le_primeCounting_mul_log 16
      have hpc : (Nat.primeCounting 16 : ℝ) = 6 := by
        norm_cast
      have hlog16 : Real.log 16 = 2 * Real.log 4 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hpc, hlog16] at h3
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    have habs : |Chebyshev.psi x - x| ≤ Real.log 4 * 16 + 16 := by
      rw [abs_le]
      constructor <;> linarith
    have hden_le : Real.sqrt 2 * (Real.log 2) ^ 2 ≤ Real.sqrt x * (Real.log x) ^ 2 := by
      have h1 : Real.sqrt 2 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      have h2 : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 := by
        have := Real.log_le_log two_pos hx; nlinarith
      exact mul_le_mul h1 h2 (sq_nonneg _) (Real.sqrt_nonneg x)
    have hden_pos : 0 < Real.sqrt 2 * (Real.log 2) ^ 2 := by positivity
    have hC_ge : C_small ≤ C := (le_max_right _ _).trans (by linarith)
    calc |Chebyshev.psi x - x|
        ≤ Real.log 4 * 16 + 16 := habs
      _ = C_small * (Real.sqrt 2 * (Real.log 2) ^ 2) := by
          simp only [C_small]; field_simp [hden_pos.ne']
      _ ≤ C * (Real.sqrt x * (Real.log x) ^ 2) :=
          mul_le_mul hC_ge hden_le hden_pos.le (by positivity)
      _ = C * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- Under `RiemannHypothesis`, Chebyshev's `θ(x)` satisfies `|θ(x) - x| ≤ C √x (log x)²` for all
`x ≥ 2`. -/
theorem abs_theta_sub_id_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_psi_sub_id_le_of_rh hRH
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ + (Real.log 4 + 6) / (Real.log 2) ^ 2, by positivity, fun x hx ↦ ?_⟩
  have h1 := hC₀ x hx
  have h2 := theta_le_psi x
  have h3 := psi_sub_theta_le hx
  have hlog_sq : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 := by
    have := Real.log_le_log two_pos hx; nlinarith
  have hdiff : Chebyshev.psi x - Chebyshev.theta x ≤
      ((Real.log 4 + 6) / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 := by
    have hpos := sq_pos_of_pos hlog2_pos
    have hlog4 : 0 ≤ Real.log 4 + 6 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    calc Chebyshev.psi x - Chebyshev.theta x
        ≤ (Real.log 4 + 6) * Real.sqrt x := h3
      _ = ((Real.log 4 + 6) / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log 2) ^ 2 := by
          field_simp [hpos.ne']
      _ ≤ ((Real.log 4 + 6) / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  rw [show Chebyshev.theta x - x = (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)
    by ring]
  have htri := abs_sub (Chebyshev.psi x - x) (Chebyshev.psi x - Chebyshev.theta x)
  rw [abs_of_nonneg (sub_nonneg.mpr h2)] at htri
  linarith

/-- Continuity of `x ↦ ∫ t in (0 : ℝ)..x, Chebyshev.psi t` on `ℝ`. -/
theorem continuous_psi1 :
    Continuous (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Chebyshev.psi t) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable Chebyshev.psi MeasureTheory.volume a b :=
    fun a b ↦ Chebyshev.psi_mono.intervalIntegrable
  exact intervalIntegral.continuous_primitive hint 0

/-- For every `x ≥ 0`, `y ↦ ∫ t in (0 : ℝ)..y, Chebyshev.psi t` has right-hand derivative
`Chebyshev.psi x` at `x` (since `ψ` is constant on `[x, ⌊x⌋₊ + 1)`). -/
theorem hasDerivWithinAt_psi1_Ioi {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, Chebyshev.psi t)
      (Chebyshev.psi x) (Set.Ioi x) x := by
  set n : ℕ := ⌊x⌋₊
  have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hconst : ∀ y ∈ Set.Ioo x ((n : ℝ) + 1), Chebyshev.psi y = Chebyshev.psi x := by
    intro y hy
    have hfl : ⌊y⌋₊ = n := by
      apply Nat.floor_eq_iff (hx.trans hy.1.le) |>.mpr
      exact ⟨(Nat.floor_le hx).trans hy.1.le, hy.2⟩
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, hfl]
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ (∫ t in (0 : ℝ)..x, Chebyshev.psi t) +
      (y - x) * Chebyshev.psi x) (Chebyshev.psi x) (Set.Ioi x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (∫ t in (0 : ℝ)..x, Chebyshev.psi t) +
        (y - x) * Chebyshev.psi x) (0 + 1 * Chebyshev.psi x) x :=
      (hasDerivAt_const x _).add (((hasDerivAt_id x).sub_const x).mul_const _)
    simpa using h1.hasDerivWithinAt
  refine hlin.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := x) (c := y) (μ := MeasureTheory.volume)
    Chebyshev.psi_mono.intervalIntegrable Chebyshev.psi_mono.intervalIntegrable
  rw [← hadd]
  congr 1
  have hcongr : ∫ t in x..y, Chebyshev.psi t = ∫ _ in x..y, Chebyshev.psi x := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hy.1.le] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt'
    · rfl
    · exact hconst t ⟨hlt', ht.2.trans_lt hy.2⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

end PaperLib.LSeries
