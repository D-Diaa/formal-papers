/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.Farey.MoebiusDilation
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Möbius Tail Sums and Logarithmic Bounds for the Mertens Function

This module defines the Mertens summatory function `PaperLib.ArithmeticFunction.mertensSum`,
establishes the real-series evaluation and explicit tail estimate for $\sum_{n \le x} \mu(n) / n^s$
on $s > 1$, and proves the unconditional logarithmic Mertens bound $M(x) = O(x / \log x)$ via an
elementary transfer from the logarithmic Prime Number Theorem bound
`Chebyshev.exists_abs_psi_sub_self_le`, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Mertens summatory function (`PaperLib.ArithmeticFunction.mertensSum`)**: defines
   $M(x) = \sum_{1 \le n \le x} \mu(n)$ with vanishing below $1$, natural-cast specialization,
   concrete evaluations at $0, 1, 2$, and trivial linear bounds.
2. **Real Möbius Dirichlet series and tail bound**: combines
   `PaperLib.ArithmeticFunction.LSeries_moebius` and `TauCeti.hasSum_nat_rpow_neg_riemannZeta_re` to
   prove
   $\sum_{n=1}^\infty \mu(n) / n^s = (\mathrm{Re}\,\zeta(s))^{-1}$ for real $s > 1$ together with
   the explicit tail inequality
   $\bigl|\sum_{1 \le n \le x} \mu(n) / n^s - (\mathrm{Re}\,\zeta(s))^{-1}\bigr| \le
   (1 + (s - 1)^{-1}) x^{1 - s}$
   for $x \ge 1$ and its `Asymptotics.IsBigO` formulation.
3. **Logarithmic Mertens bound**: derives the pointwise convolution identity
   $\mu(n)\log n = -(\mu \ast \Lambda)(n)$ from $(\mu \ast \zeta)\cdot \log = 0$, sums over
   $1 \le n \le x$ to obtain $\sum_{n \le x} \mu(n)\log n = -\sum_{a \le x} \mu(a)\psi(x/a)$,
   combines `ArithmeticFunction.sum_Icc_floor_moebius_mul_floor_div_eq_one` with
   `Chebyshev.exists_abs_psi_sub_self_le 2` across the three ranges $a \le x / e^2$,
   $x / e^2 < a \le x / 2$, and $x / 2 < a \le x$ to prove
   $\bigl|\sum_{n \le x} \mu(n)\log n\bigr| \le C x$, and applies discrete Abel summation to deduce
   $|M(x)| \le C' x / \log x$ for $x \ge 2$ and
   `PaperLib.ArithmeticFunction.isBigO_mertensSum_div_log`.

## Main definitions

- `PaperLib.ArithmeticFunction.mertensSum`: the Mertens summatory function
  $M(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} \mu(n)$.

## Main results

- `PaperLib.ArithmeticFunction.mertensSum_def`, `PaperLib.ArithmeticFunction.mertensSum_of_lt_one`,
  `PaperLib.ArithmeticFunction.mertensSum_zero`, `PaperLib.ArithmeticFunction.mertensSum_one`,
  `PaperLib.ArithmeticFunction.mertensSum_natCast`,
  `PaperLib.ArithmeticFunction.mertensSum_eq_mertensSum_floor`,
  `PaperLib.ArithmeticFunction.mertensSum_two`,
  `PaperLib.ArithmeticFunction.abs_mertensSum_le_floor`,
  `PaperLib.ArithmeticFunction.abs_mertensSum_le`: basic API, exact values, and trivial bounds for
  the Mertens function $M(x)$.
- `PaperLib.ArithmeticFunction.summable_moebius_div_rpow_real`,
  `PaperLib.ArithmeticFunction.hasSum_moebius_div_rpow_real`,
  `PaperLib.ArithmeticFunction.tsum_moebius_div_rpow_real`,
  `PaperLib.ArithmeticFunction.abs_sum_Icc_moebius_div_rpow_sub_inv_riemannZeta_le`,
  `PaperLib.ArithmeticFunction.isBigO_sum_Icc_moebius_div_rpow_sub_inv_riemannZeta`: real
  convergence, value $(\mathrm{Re}\,\zeta(s))^{-1}$, explicit tail bound, and asymptotic tail
  estimate for $s > 1$.
- `PaperLib.ArithmeticFunction.moebius_mul_log_eq_neg_conv_vonMangoldt`,
  `PaperLib.ArithmeticFunction.sum_Icc_moebius_mul_log_eq_neg_sum_psi`,
  `PaperLib.ArithmeticFunction.exists_abs_sum_Icc_moebius_mul_log_le`,
  `PaperLib.ArithmeticFunction.exists_abs_mertensSum_le_div_log`,
  `PaperLib.ArithmeticFunction.isBigO_mertensSum_div_log`: convolution identity, Chebyshev-weighted
  sum identity, linear bound for $\sum_{n \le x} \mu(n)\log n$, and the logarithmic Mertens bound.

## References

- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  doi:10.1007/978-3-662-28579-4.
- J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), 64–94, doi:10.1215/ijm/1255631807.

## Tags

Möbius function, Mertens function, Dirichlet series, Riemann zeta function, Abel summation
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace PaperLib.ArithmeticFunction

/-! ### The Mertens Function -/

section MertensSum

/-- The Mertens summatory function $M(x) = \sum_{1 \le n \le x} \mu(n)$ summing the Möbius
function over positive integers $n \le \lfloor x \rfloor_+$. -/
@[expose] noncomputable def mertensSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ)

/-- Definitional equality for `PaperLib.ArithmeticFunction.mertensSum`. -/
theorem mertensSum_def (x : ℝ) :
    mertensSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) :=
  rfl

/-- For `x < 1`, `PaperLib.ArithmeticFunction.mertensSum x` vanishes. -/
theorem mertensSum_of_lt_one {x : ℝ} (hx : x < 1) : mertensSum x = 0 := by
  simp [mertensSum_def, Nat.floor_eq_zero.mpr hx]

/-- At `x = 0`, `PaperLib.ArithmeticFunction.mertensSum 0 = 0`. -/
@[simp, grind =]
theorem mertensSum_zero : mertensSum 0 = 0 :=
  mertensSum_of_lt_one zero_lt_one

/-- At `x = 1`, `PaperLib.ArithmeticFunction.mertensSum 1 = 1`. -/
@[simp, grind =]
theorem mertensSum_one : mertensSum 1 = 1 := by
  simp [mertensSum_def]

/-- Evaluation of `PaperLib.ArithmeticFunction.mertensSum` at a natural number cutoff. -/
theorem mertensSum_natCast (N : ℕ) :
    mertensSum (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) := by
  rw [mertensSum_def, Nat.floor_natCast]

/-- `PaperLib.ArithmeticFunction.mertensSum` depends only on `⌊x⌋₊`. -/
theorem mertensSum_eq_mertensSum_floor (x : ℝ) :
    mertensSum x = mertensSum (⌊x⌋₊ : ℝ) := by
  rw [mertensSum_def, mertensSum_natCast]

/-- Concrete witness: `PaperLib.ArithmeticFunction.mertensSum 2 = 0`. -/
theorem mertensSum_two : mertensSum 2 = 0 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, mertensSum_natCast]
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp [moebius_apply_prime Nat.prime_two]

/-- Trivial floor bound `|mertensSum x| ≤ ⌊x⌋₊`. -/
theorem abs_mertensSum_le_floor (x : ℝ) : |mertensSum x| ≤ (⌊x⌋₊ : ℝ) := by
  rw [mertensSum_def]
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(moebius n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ by exact_mod_cast abs_moebius_le_one (n := n)
    _ = (⌊x⌋₊ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

/-- Trivial linear bound `|mertensSum x| ≤ x` for `0 ≤ x`. -/
theorem abs_mertensSum_le {x : ℝ} (hx : 0 ≤ x) : |mertensSum x| ≤ x :=
  (abs_mertensSum_le_floor x).trans (Nat.floor_le hx)

end MertensSum

/-! ### Real Möbius Dirichlet Series and Tail Bounds -/

section MoebiusTail

private lemma abs_moebius_div_rpow_le (s : ℝ) (n : ℕ) :
    |(moebius n : ℝ) / (n : ℝ) ^ s| ≤ (n : ℝ) ^ (-s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [ArithmeticFunction.map_zero, Int.cast_zero, CharP.cast_eq_zero, zero_div, abs_zero]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn_pos s
    rw [abs_div, abs_of_pos hpow_pos, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr hpow_pos.le) ?_
    exact_mod_cast abs_moebius_le_one (n := n)

/-- For every real $s > 1$, the real series $\sum_{n=0}^\infty \mu(n) / n^s$ is summable. -/
theorem summable_moebius_div_rpow_real {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ (moebius n : ℝ) / (n : ℝ) ^ s) := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s)) :=
    (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).summable
  refine .of_norm_bounded hsum fun n ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_moebius_div_rpow_le s n

private lemma complex_ofReal_moebius_div_rpow_eq_term (s : ℝ) (n : ℕ) :
    (((moebius n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) =
      LSeries.term (fun k : ℕ ↦ (moebius k : ℂ)) (s : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_intCast,
      ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]

/-- For every real $s > 1$, $\sum_{n=0}^\infty \mu(n) / n^s = (\mathrm{Re}\,\zeta(s))^{-1}$. -/
theorem tsum_moebius_div_rpow_real {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, (moebius n : ℝ) / (n : ℝ) ^ s) = ((riemannZeta (s : ℂ)).re)⁻¹ := by
  have hC : (((∑' n : ℕ, (moebius n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ)) =
      (riemannZeta (s : ℂ))⁻¹ := by
    rw [Complex.ofReal_tsum]
    calc (∑' n : ℕ, (((moebius n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ))
        = LSeries (fun k : ℕ ↦ (moebius k : ℂ)) (s : ℂ) := by
          refine tsum_congr fun n ↦ complex_ofReal_moebius_div_rpow_eq_term s n
      _ = (riemannZeta (s : ℂ))⁻¹ := by
          have hs' : 1 < (s : ℂ).re := by simpa using hs
          exact LSeries_moebius hs'
  have him : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
  have hζ_eq : riemannZeta (s : ℂ) = (((riemannZeta (s : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [him])
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, hζ_eq, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
  exact hre

/-- For every real $s > 1$, `fun n : ℕ ↦ (moebius n : ℝ) / (n : ℝ) ^ s` sums to
`((riemannZeta (s : ℂ)).re)⁻¹`. -/
theorem hasSum_moebius_div_rpow_real {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ (moebius n : ℝ) / (n : ℝ) ^ s) ((riemannZeta (s : ℂ)).re)⁻¹ := by
  rw [← tsum_moebius_div_rpow_real hs]
  exact (summable_moebius_div_rpow_real hs).hasSum

/-- Explicit Möbius tail bound: for every real $s > 1$ and $x \ge 1$,
$\left|\sum_{1 \le n \le x} \frac{\mu(n)}{n^s} - (\mathrm{Re}\,\zeta(s))^{-1}\right|
  \le \left(1 + \frac{1}{s - 1}\right) x^{1 - s}$. -/
theorem abs_sum_Icc_moebius_div_rpow_sub_inv_riemannZeta_le {s : ℝ} (hs : 1 < s)
    {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) / (n : ℝ) ^ s) - ((riemannZeta (s : ℂ)).re)⁻¹| ≤
      (1 + 1 / (s - 1)) * x ^ (1 - s) := by
  let f : ℕ → ℝ := fun n ↦ (moebius n : ℝ) / (n : ℝ) ^ s
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-s)
  let M : ℕ := ⌊x⌋₊
  have hf_sum : Summable f := summable_moebius_div_rpow_real hs
  have hg_sum : Summable g := (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hs).summable
  -- Step 1: Express the partial-sum error as the tail sum and majorize by `∑' k, g (k + M + 1)`.
  have hrange : ∑ n ∈ Finset.Icc 1 M, f n = ∑ n ∈ Finset.range (M + 1), f n := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  have hsplit := hf_sum.sum_add_tsum_nat_add (M + 1)
  rw [tsum_moebius_div_rpow_real hs] at hsplit
  have hdiff : (∑ n ∈ Finset.Icc 1 M, f n) - ((riemannZeta (s : ℂ)).re)⁻¹ =
      -∑' k : ℕ, f (k + (M + 1)) := by
    rw [hrange]
    linarith
  have hf_tail_sum : Summable (fun k : ℕ ↦ f (k + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).mpr hf_sum
  have hg_tail_sum : Summable (fun k : ℕ ↦ g (k + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).mpr hg_sum
  have htail_le : |∑' k : ℕ, f (k + (M + 1))| ≤ ∑' k : ℕ, g (k + (M + 1)) := by
    calc |∑' k : ℕ, f (k + (M + 1))|
        ≤ ∑' k : ℕ, |f (k + (M + 1))| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_tail_sum.norm
      _ ≤ ∑' k : ℕ, g (k + (M + 1)) :=
          hf_tail_sum.abs.tsum_le_tsum (fun k ↦ abs_moebius_div_rpow_le s (k + (M + 1)))
            hg_tail_sum
  -- Step 2: Peel off `g (M + 1)` and compare the remaining tail with `∫_{M+1}^∞ t^(-s) dt`.
  have hg_split : ∑' k : ℕ, g (k + (M + 1)) =
      g (M + 1) + ∑' k : ℕ, ((k + (M + 1) + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [hg_tail_sum.tsum_eq_zero_add, zero_add]
    refine congrArg (g (M + 1) + ·) (tsum_congr fun k ↦ ?_)
    dsimp only [g]
    congr 1
    push_cast
    ring
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hM1_ge_x : x ≤ ((M + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hfirst : g (M + 1) ≤ x ^ (1 - s) := by
    dsimp only [g]
    calc ((M + 1 : ℕ) : ℝ) ^ (-s)
        ≤ x ^ (-s) := Real.rpow_le_rpow_of_nonpos hx_pos hM1_ge_x (by linarith)
      _ ≤ x ^ (1 - s) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-s)) (Set.Ici ((M + 1 : ℕ) : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hM1_pos ha) hab (by linarith)
  have hint_on : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (-s))
      (Set.Ioi ((M + 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hM1_pos
  have hnonneg : ∀ t ∈ Set.Ioi ((M + 1 : ℕ) : ℝ), 0 ≤ t ^ (-s) := fun t ht ↦
    Real.rpow_nonneg (lt_trans hM1_pos ht).le (-s)
  have htsum_int : ∑' k : ℕ, ((k + (M + 1) + 1 : ℕ) : ℝ) ^ (-s) ≤
      ∫ t in Set.Ioi ((M + 1 : ℕ) : ℝ), t ^ (-s) :=
    hanti.tsum_comp_add_le_integral (M + 1) hint_on hnonneg
  have hint_val : ∫ t in Set.Ioi ((M + 1 : ℕ) : ℝ), t ^ (-s) =
      ((M + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hM1_pos, show -s + 1 = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  -- Step 3: Combine the leading term and integral bound using `x ≤ M + 1`.
  have hsecond : ∑' k : ℕ, ((k + (M + 1) + 1 : ℕ) : ℝ) ^ (-s) ≤ (1 / (s - 1)) * x ^ (1 - s) := by
    calc ∑' k : ℕ, ((k + (M + 1) + 1 : ℕ) : ℝ) ^ (-s)
        ≤ ((M + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1) := htsum_int.trans_eq hint_val
      _ ≤ x ^ (1 - s) / (s - 1) := by
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          exact Real.rpow_le_rpow_of_nonpos hx_pos hM1_ge_x (by linarith)
      _ = (1 / (s - 1)) * x ^ (1 - s) := by ring
  calc |(∑ n ∈ Finset.Icc 1 M, f n) - ((riemannZeta (s : ℂ)).re)⁻¹|
      = |∑' k : ℕ, f (k + (M + 1))| := by rw [hdiff, abs_neg]
    _ ≤ g (M + 1) + ∑' k : ℕ, ((k + (M + 1) + 1 : ℕ) : ℝ) ^ (-s) := htail_le.trans_eq hg_split
    _ ≤ x ^ (1 - s) + (1 / (s - 1)) * x ^ (1 - s) := add_le_add hfirst hsecond
    _ = (1 + 1 / (s - 1)) * x ^ (1 - s) := by ring

/-- Asymptotic Möbius tail bound: for every real $s > 1$,
$\sum_{1 \le n \le x} \mu(n) / n^s - (\mathrm{Re}\,\zeta(s))^{-1} = O(x^{1 - s})$ as
$x \to \infty$. -/
theorem isBigO_sum_Icc_moebius_div_rpow_sub_inv_riemannZeta {s : ℝ} (hs : 1 < s) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) / (n : ℝ) ^ s) -
      ((riemannZeta (s : ℂ)).re)⁻¹) =O[Filter.atTop] (fun x : ℝ ↦ x ^ (1 - s)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 + 1 / (s - 1), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) (1 - s))]
  exact abs_sum_Icc_moebius_div_rpow_sub_inv_riemannZeta_le hs hx

end MoebiusTail

/-! ### Logarithmic Mertens Function and Prime Number Theorem Transfer -/

section MertensLogBound

private lemma pmul_mul_log (f g : ArithmeticFunction ℝ) :
    (f * g).pmul ArithmeticFunction.log =
      (f.pmul ArithmeticFunction.log) * g + f * (g.pmul ArithmeticFunction.log) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [pmul_apply, ArithmeticFunction.mul_apply, add_apply, ArithmeticFunction.log_apply]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, _⟩
    have hx1 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (hmul.symm ▸ hn))
    have hx2 : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hmul.symm ▸ hn))
    rw [← hmul, Nat.cast_mul, Real.log_mul hx1 hx2]
    ring

private lemma one_pmul_log_eq_zero :
    (1 : ArithmeticFunction ℝ).pmul ArithmeticFunction.log = 0 := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [ArithmeticFunction.one_apply_ne hn]

private lemma zeta_pmul_log_eq_log :
    (ζ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log = ArithmeticFunction.log := by
  ext n
  rcases eq_or_ne n 0 with rfl | _ <;> simp

/-- Pointwise logarithmic Möbius-von Mangoldt convolution identity: for every $n \in \mathbb{N}$,
$\mu(n)\log n = -\sum_{d \mid n} \mu(d)\Lambda(n / d)$. -/
theorem moebius_mul_log_eq_neg_conv_vonMangoldt (n : ℕ) :
    (moebius n : ℝ) * Real.log n =
      -(∑ d ∈ n.divisors, (moebius d : ℝ) * vonMangoldt (n / d)) := by
  have hderiv : (0 : ArithmeticFunction ℝ) =
      ((moebius : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) * ζ +
        (moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log := by
    have h0 := congrArg (·.pmul ArithmeticFunction.log)
      (coe_moebius_mul_coe_zeta (R := ℝ))
    rw [pmul_mul_log, one_pmul_log_eq_zero, zeta_pmul_log_eq_log] at h0
    exact h0.symm
  rw [moebius_mul_log_eq_vonMangoldt] at hderiv
  have hmul : (moebius : ArithmeticFunction ℝ).pmul ArithmeticFunction.log =
      -((moebius : ArithmeticFunction ℝ) * vonMangoldt) := by
    calc (moebius : ArithmeticFunction ℝ).pmul ArithmeticFunction.log
        = ((moebius : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) *
            ((ζ : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ)) := by
          rw [coe_zeta_mul_coe_moebius, mul_one]
      _ = (((moebius : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) * ζ) *
            (moebius : ArithmeticFunction ℝ) := (mul_assoc _ _ _).symm
      _ = (-vonMangoldt) * (moebius : ArithmeticFunction ℝ) := by
          rw [eq_neg_of_add_eq_zero_left hderiv.symm]
      _ = -((moebius : ArithmeticFunction ℝ) * vonMangoldt) := by ring
  have hn := DFunLike.congr_fun hmul n
  simp only [pmul_apply, intCoe_apply, ArithmeticFunction.log_apply, neg_apply,
    ArithmeticFunction.mul_apply] at hn
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ (moebius x : ℝ) * vonMangoldt y)] at hn
  exact hn

private lemma sum_Icc_conv_eq {x : ℝ} (hx : 0 ≤ x) (f g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, f a * ∑ b ∈ Finset.Icc 1 ⌊x / a⌋₊, g b := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 / p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨hn1, hnX⟩, hdvd, _⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn1
    have hdX : d ≤ ⌊x⌋₊ := (Nat.le_of_dvd hn1 hdvd).trans hnX
    have hq0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd0
    have hqX : n / d ≤ ⌊x / d⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hd0)).mpr ?_)
      calc (d : ℝ) * ((n / d : ℕ) : ℝ)
          = ((d * (n / d) : ℕ) : ℝ) := by push_cast; rfl
        _ = (n : ℝ) := by rw [Nat.mul_div_cancel' hdvd]
        _ ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr hnX
        _ ≤ x := Nat.floor_le hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdX⟩, Finset.mem_Icc.mpr ⟨hq0, hqX⟩⟩
  · rintro ⟨a, b⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨ha1, _⟩, hb1, hbX⟩
    have hab_pos : 1 ≤ a * b := Nat.mul_pos ha1 hb1
    have hab_le : a * b ≤ ⌊x⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_mul]
      refine (le_div_iff₀' (Nat.cast_pos.mpr ha1)).mp ?_
      exact (Nat.cast_le.mpr hbX).trans (Nat.floor_le (div_nonneg hx (Nat.cast_nonneg a)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hab_pos, hab_le⟩,
      Nat.mem_divisors.mpr ⟨⟨b, rfl⟩, Nat.ne_of_gt hab_pos⟩⟩
  · rintro ⟨n, d⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisors] at hp
    ext
    · exact Nat.mul_div_cancel' hp.2.1
    · rfl
  · rintro ⟨a, b⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right b hq.1.1))
  · rintro ⟨n, d⟩ _
    rfl

/-- Summatory Chebyshev-weighted Möbius identity: for every real $x \ge 1$,
$\sum_{1 \le n \le x} \mu(n)\log n = -\sum_{1 \le a \le x} \mu(a)\psi(x / a)$. -/
theorem sum_Icc_moebius_mul_log_eq_neg_sum_psi {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n =
      -∑ a ∈ Finset.Icc 1 ⌊x⌋₊, (moebius a : ℝ) * Chebyshev.psi (x / a) := by
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n) =
      -∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, (moebius d : ℝ) * vonMangoldt (n / d) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ moebius_mul_log_eq_neg_conv_vonMangoldt n
  rw [h1, sum_Icc_conv_eq (zero_le_one.trans hx) (fun d ↦ (moebius d : ℝ)) vonMangoldt]
  simp_rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

private lemma two_le_log_sub_log_of_le_div_exp_two {x t : ℝ} (ht1 : 1 ≤ t)
    (htb : t ≤ x / Real.exp 2) :
    2 ≤ Real.log x - Real.log t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htexp : t * Real.exp 2 ≤ x := (le_div_iff₀ (Real.exp_pos 2)).mp htb
  have h := Real.log_le_log (mul_pos ht_pos (Real.exp_pos 2)) htexp
  rw [Real.log_mul ht_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h
  linarith

private lemma sum_Icc_inv_mul_log_div_sq_le (x : ℝ) :
    ∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
      ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹ ≤ (3 / 4 : ℝ) := by
  let M : ℕ := ⌊x / Real.exp 2⌋₊
  rcases eq_or_ne M 0 with hM0 | hM0
  · simp [M, hM0]; norm_num
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hdiv_ge1 : 1 ≤ x / Real.exp 2 := by
    by_contra hlt
    push Not at hlt
    exact hM0 (Nat.floor_eq_zero.mpr hlt)
  have hexp2_le : Real.exp 2 ≤ x := by
    simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos 2)).mp hdiv_ge1
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hexp2_le
  have h2_le_logx : 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hexp2_le
    rwa [Real.log_exp] at h
  -- Step 1: Split off the `a = 1` term, bounded by `(log x)⁻² ≤ 1 / 4`.
  have hsplit : ∑ a ∈ Finset.Icc 1 M, ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹ =
      ((1 : ℝ) * (Real.log (x / (1 : ℝ))) ^ 2)⁻¹ +
        ∑ a ∈ Finset.Icc 2 M, ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹ := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < M + 1), Finset.Ico_add_one_right_eq_Icc]
    norm_cast
  have hfirst : ((1 : ℝ) * (Real.log (x / (1 : ℝ))) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) := by
    rw [div_one, one_mul, inv_eq_one_div]
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    nlinarith
  -- Step 2: Compare `a ∈ [2, M]` against the integral of `1 / (t * (log x - log t)^2)`.
  have hsecond : ∑ a ∈ Finset.Icc 2 M, ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹ ≤
      (1 / 2 : ℝ) := by
    by_cases hM2 : M < 2
    · have hM_eq : M = 1 := by omega
      simp [hM_eq]
    have hM_ge2 : 2 ≤ M := le_of_not_gt hM2
    let u : ℝ → ℝ := fun t ↦ t * (Real.log x - Real.log t) ^ 2
    let g : ℝ → ℝ := fun t ↦ (t * (Real.log x - Real.log t) ^ 2)⁻¹
    let b : ℝ := x / Real.exp 2
    have hb_ge2 : 2 ≤ b := by
      have h2_le_M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      exact h2_le_M.trans (Nat.floor_le (by positivity))
    have hu_cont : ContinuousOn u (Set.Icc 1 b) := by
      refine continuousOn_id.mul ((continuousOn_const.sub ?_).pow 2)
      exact Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    have hu_deriv : ∀ t ∈ interior (Set.Icc 1 b),
        HasDerivWithinAt u ((Real.log x - Real.log t) * (Real.log x - Real.log t - 2))
          (interior (Set.Icc 1 b)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.log x - Real.log z) (-t⁻¹) t := by
        simpa using (hasDerivAt_const t (Real.log x)).fun_sub (Real.hasDerivAt_log ht_pos.ne')
      have h2 : HasDerivAt (fun z : ℝ ↦ (Real.log x - Real.log z) ^ 2)
          (2 * (Real.log x - Real.log t) ^ 1 * (-t⁻¹)) t := h1.pow 2
      have h3 := (hasDerivAt_id t).mul h2
      refine (h3.congr_deriv ?_).hasDerivWithinAt
      simp only [id_eq, one_mul, pow_one]
      field_simp [ht_pos.ne']
      ring
    have hu_deriv_nonneg : ∀ t ∈ interior (Set.Icc 1 b),
        0 ≤ (Real.log x - Real.log t) * (Real.log x - Real.log t - 2) := by
      intro t ht
      rw [interior_Icc] at ht
      have hlog := two_le_log_sub_log_of_le_div_exp_two ht.1.le ht.2.le
      nlinarith
    have hu_mono : MonotoneOn u (Set.Icc 1 b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 b) hu_cont hu_deriv hu_deriv_nonneg
    have hu_pos : ∀ t ∈ Set.Icc 1 b, 0 < u t := fun t ht ↦
      mul_pos (lt_of_lt_of_le zero_lt_one ht.1)
        (pow_pos (by linarith [two_le_log_sub_log_of_le_div_exp_two ht.1 ht.2]) 2)
    have hMb : (M : ℝ) ≤ b := Nat.floor_le (by positivity)
    have hg_anti : AntitoneOn g (Set.Icc ((1 : ℕ) : ℝ) (M : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      have ht₁' : t₁ ∈ Set.Icc 1 b := ⟨by simpa using ht₁.1, ht₁.2.trans hMb⟩
      have ht₂' : t₂ ∈ Set.Icc 1 b := ⟨by simpa using ht₂.1, ht₂.2.trans hMb⟩
      exact (inv_le_inv₀ (hu_pos t₂ ht₂') (hu_pos t₁ ht₁')).mpr (hu_mono ht₁' ht₂' ht₁₂)
    have hsum_Ico : ∑ a ∈ Finset.Icc 2 M, ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹ =
        ∑ i ∈ Finset.Ico 1 M, g ((i + 1 : ℕ) : ℝ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        Finset.sum_Ico_eq_sum_range, show M + 1 - 2 = M - 1 by omega]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      dsimp only [g]
      rw [show (2 + k : ℕ) = k + 2 by omega, show (1 + k + 1 : ℕ) = k + 2 by omega,
        Real.log_div hx_pos.ne' hk_pos.ne']
    have hle_int_M : ∑ i ∈ Finset.Ico 1 M, g ((i + 1 : ℕ) : ℝ) ≤ ∫ t in (1 : ℝ)..(M : ℝ), g t := by
      simpa only [Nat.cast_one] using AntitoneOn.sum_le_integral_Ico hM1 hg_anti
    have hg_cont : ContinuousOn g (Set.Icc 1 b) :=
      ContinuousOn.inv₀ hu_cont fun t ht ↦ (hu_pos t ht).ne'
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hle_int_b : ∫ t in (1 : ℝ)..(M : ℝ), g t ≤ ∫ t in (1 : ℝ)..b, g t := by
      have hMb_int : IntervalIntegrable g MeasureTheory.volume (M : ℝ) b :=
        (hg_cont.mono (Set.Icc_subset_Icc h1M le_rfl)).intervalIntegrable_of_Icc hMb
      have h1M_int : IntervalIntegrable g MeasureTheory.volume 1 (M : ℝ) :=
        (hg_cont.mono (Set.Icc_subset_Icc le_rfl hMb)).intervalIntegrable_of_Icc h1M
      rw [← intervalIntegral.integral_add_adjacent_intervals h1M_int hMb_int]
      refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hMb fun t ht ↦ ?_)
      exact inv_nonneg.mpr (hu_pos t ⟨h1M.trans ht.1, ht.2⟩).le
    have hF_deriv : ∀ t ∈ Set.uIcc (1 : ℝ) b,
        HasDerivAt (fun z : ℝ ↦ (Real.log x - Real.log z)⁻¹) (g t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hne : Real.log x - Real.log t ≠ 0 := by
        linarith [two_le_log_sub_log_of_le_div_exp_two ht.1 ht.2]
      have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log x - Real.log z) (-t⁻¹) t := by
        simpa using (hasDerivAt_const t (Real.log x)).fun_sub (Real.hasDerivAt_log ht_pos.ne')
      refine (hd1.inv hne).congr_deriv ?_
      dsimp only [g]
      field_simp [ht_pos.ne', hne]
    have hint_b : ∫ t in (1 : ℝ)..b, g t =
        (Real.log x - Real.log b)⁻¹ - (Real.log x - Real.log 1)⁻¹ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (hg_cont.intervalIntegrable_of_Icc (by linarith))
    have hb_eval : (Real.log x - Real.log b)⁻¹ - (Real.log x - Real.log 1)⁻¹ ≤ (1 / 2 : ℝ) := by
      have hlogb : Real.log x - Real.log b = 2 := by
        dsimp only [b]
        rw [Real.log_div hx_pos.ne' (Real.exp_pos 2).ne', Real.log_exp]
        ring
      rw [hlogb, Real.log_one, sub_zero]
      have hinv_nn : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.mpr (by linarith)
      linarith
    calc ∑ a ∈ Finset.Icc 2 M, ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹
        = ∑ i ∈ Finset.Ico 1 M, g ((i + 1 : ℕ) : ℝ) := hsum_Ico
      _ ≤ ∫ t in (1 : ℝ)..(M : ℝ), g t := hle_int_M
      _ ≤ ∫ t in (1 : ℝ)..b, g t := hle_int_b
      _ = (Real.log x - Real.log b)⁻¹ - (Real.log x - Real.log 1)⁻¹ := hint_b
      _ ≤ (1 / 2 : ℝ) := hb_eval
  linarith [hsplit, hfirst, hsecond]

private lemma abs_psi_sub_floor_le {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hpsi : ∀ u : ℝ, 2 ≤ u → |Chebyshev.psi u - u| ≤ C₂ * u / (Real.log u) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {a : ℕ} (ha : a ∈ Finset.Icc 1 ⌊x⌋₊) :
    |Chebyshev.psi (x / (a : ℝ)) - (⌊x / (a : ℝ)⌋₊ : ℝ)| ≤ 1 +
      if a ≤ ⌊x / Real.exp 2⌋₊ then C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2
      else if a ≤ ⌊x / 2⌋₊ then C₂ * Real.exp 2 / (Real.log 2) ^ 2
      else 0 := by
  rw [Finset.mem_Icc] at ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha.1
  have hax : (a : ℝ) ≤ x := (Nat.cast_le.mpr ha.2).trans (Nat.floor_le (zero_le_one.trans hx))
  have hxa_ge1 : 1 ≤ x / (a : ℝ) := (one_le_div ha_pos).mpr hax
  have hfract : |x / (a : ℝ) - (⌊x / (a : ℝ)⌋₊ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
    linarith [Nat.lt_floor_add_one (x / (a : ℝ))]
  split_ifs with h1 h2
  · have h2le : 2 ≤ x / (a : ℝ) := by
      have hle : (a : ℝ) ≤ x / Real.exp 2 :=
        (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      have hexp : Real.exp 2 ≤ x / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by
        rw [mul_comm]; exact (le_div_iff₀ (Real.exp_pos 2)).mp hle)
      have h2exp : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      exact h2exp.trans hexp
    have htri := abs_sub_le (Chebyshev.psi (x / (a : ℝ))) (x / (a : ℝ)) (⌊x / (a : ℝ)⌋₊ : ℝ)
    linarith [hpsi (x / (a : ℝ)) h2le, hfract]
  · have hxa_ge2 : 2 ≤ x / (a : ℝ) := by
      have hle : (a : ℝ) ≤ x / 2 := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
      refine (le_div_iff₀ ha_pos).mpr ?_
      linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hle]
    have hxa_lt_exp2 : x / (a : ℝ) < Real.exp 2 := by
      have hgt : x / Real.exp 2 < (a : ℝ) :=
        (Nat.lt_floor_add_one (x / Real.exp 2)).trans_le
          (by exact_mod_cast Nat.succ_le_of_lt (not_le.mp h1))
      exact (div_lt_iff₀ ha_pos).mpr (by
        rw [mul_comm]; exact (div_lt_iff₀ (Real.exp_pos 2)).mp hgt)
    have hlog_ge : Real.log 2 ≤ Real.log (x / (a : ℝ)) :=
      Real.log_le_log (by norm_num) hxa_ge2
    have hbd : C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2 ≤
        C₂ * Real.exp 2 / (Real.log 2) ^ 2 := by
      have _ := hC₂_pos
      gcongr
    have htri := abs_sub_le (Chebyshev.psi (x / (a : ℝ))) (x / (a : ℝ)) (⌊x / (a : ℝ)⌋₊ : ℝ)
    linarith [hpsi (x / (a : ℝ)) hxa_ge2, hbd, hfract]
  · have hxa_lt2 : x / (a : ℝ) < 2 := by
      have hgt : x / 2 < (a : ℝ) :=
        (Nat.lt_floor_add_one (x / 2)).trans_le
          (by exact_mod_cast Nat.succ_le_of_lt (not_le.mp h2))
      refine (div_lt_iff₀ ha_pos).mpr ?_
      linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hgt]
    have hfl : ⌊x / (a : ℝ)⌋₊ = 1 :=
      Nat.floor_eq_iff (by positivity) |>.mpr ⟨by exact_mod_cast hxa_ge1, by push_cast; linarith⟩
    rw [Chebyshev.psi_eq_zero_of_lt_two hxa_lt2, hfl, Nat.cast_one, zero_sub, abs_neg, abs_one,
      add_zero]

/-- Linear bound for the logarithmically weighted Mertens sum: there exists $C > 0$ such that
for all real $x \ge 1$,
$\left|\sum_{1 \le n \le x} \mu(n)\log n\right| \le C x$. -/
theorem exists_abs_sum_Icc_moebius_mul_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n| ≤ C * x := by
  obtain ⟨C₂, hC₂_pos, hpsi⟩ := Chebyshev.exists_abs_psi_sub_self_le 2
  let C : ℝ := 2 + (3 / 4 : ℝ) * C₂ + C₂ * Real.exp 2 / (2 * (Real.log 2) ^ 2)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  -- Step 1: Subtract the Meissel–Möbius identity `∑ μ(a) ⌊x/a⌋₊ = 1` from `-∑ μ(a) ψ(x/a)`.
  have hL := sum_Icc_moebius_mul_log_eq_neg_sum_psi hx
  have hmeissel : ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, (moebius a : ℝ) * (⌊x / (a : ℝ)⌋₊ : ℝ) = 1 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      congrArg (Int.cast (R := ℝ)) (sum_Icc_floor_moebius_mul_floor_div_eq_one hx)
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n) + 1 =
      -∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
        (moebius a : ℝ) * (Chebyshev.psi (x / (a : ℝ)) - (⌊x / (a : ℝ)⌋₊ : ℝ)) := by
    calc (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n) + 1
        = (-∑ a ∈ Finset.Icc 1 ⌊x⌋₊, (moebius a : ℝ) * Chebyshev.psi (x / a)) +
            ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, (moebius a : ℝ) * (⌊x / (a : ℝ)⌋₊ : ℝ) := by
          rw [hL, hmeissel]
      _ = -∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
            (moebius a : ℝ) * (Chebyshev.psi (x / (a : ℝ)) - (⌊x / (a : ℝ)⌋₊ : ℝ)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
  have hL_abs : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n| ≤
      1 + ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, |Chebyshev.psi (x / (a : ℝ)) - (⌊x / (a : ℝ)⌋₊ : ℝ)| := by
    have hstep : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n =
        (-∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
          (moebius a : ℝ) * (Chebyshev.psi (x / (a : ℝ)) - (⌊x / (a : ℝ)⌋₊ : ℝ))) - 1 := by
      linarith
    rw [hstep]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_one, add_comm]
    refine add_le_add le_rfl
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := a))
  -- Step 2: Sum the three-range pointwise `ψ` bound across `a ≤ ⌊x⌋₊`.
  have hsum_bd : ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, |Chebyshev.psi (x / (a : ℝ)) - (⌊x / (a : ℝ)⌋₊ : ℝ)| ≤
      (⌊x⌋₊ : ℝ) +
        (∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
          C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2) +
        (∑ _a ∈ Finset.Icc 1 ⌊x / 2⌋₊, C₂ * Real.exp 2 / (Real.log 2) ^ 2) := by
    calc ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, |Chebyshev.psi (x / (a : ℝ)) - (⌊x / (a : ℝ)⌋₊ : ℝ)|
        ≤ ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, (1 +
            (if a ≤ ⌊x / Real.exp 2⌋₊ then
              C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2 else 0) +
            (if a ≤ ⌊x / 2⌋₊ then C₂ * Real.exp 2 / (Real.log 2) ^ 2 else 0)) := by
          refine Finset.sum_le_sum fun a ha ↦ (abs_psi_sub_floor_le hC₂_pos hpsi hx ha).trans ?_
          have hbd_nn : 0 ≤ C₂ * Real.exp 2 / (Real.log 2) ^ 2 := by positivity
          split_ifs <;> linarith
      _ = (⌊x⌋₊ : ℝ) +
          (∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
            if a ≤ ⌊x / Real.exp 2⌋₊ then
              C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2 else 0) +
          (∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
            if a ≤ ⌊x / 2⌋₊ then C₂ * Real.exp 2 / (Real.log 2) ^ 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ (⌊x⌋₊ : ℝ) +
          (∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
            C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2) +
          (∑ _a ∈ Finset.Icc 1 ⌊x / 2⌋₊, C₂ * Real.exp 2 / (Real.log 2) ^ 2) := by
          refine add_le_add (add_le_add le_rfl ?_) ?_
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) (fun a _ _ ↦ by positivity)
            rw [Finset.mem_filter, Finset.mem_Icc] at ha
            exact Finset.mem_Icc.mpr ⟨ha.1.1, ha.2⟩
          · rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) (fun a _ _ ↦ by positivity)
            rw [Finset.mem_filter, Finset.mem_Icc] at ha
            exact Finset.mem_Icc.mpr ⟨ha.1.1, ha.2⟩
  -- Step 3: Bound the first and second subranges linearly in `x`.
  have hreg1 : ∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
      C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) * C₂ * x := by
    have heq : ∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
        C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2 =
        (C₂ * x) * ∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
          ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_inv, ← div_eq_mul_inv]
      ring
    rw [heq]
    calc (C₂ * x) * ∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
          ((a : ℝ) * (Real.log (x / (a : ℝ))) ^ 2)⁻¹
        ≤ (C₂ * x) * (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_log_div_sq_le x) (by positivity)
      _ = (3 / 4 : ℝ) * C₂ * x := by ring
  have hreg2 : ∑ _a ∈ Finset.Icc 1 ⌊x / 2⌋₊, C₂ * Real.exp 2 / (Real.log 2) ^ 2 ≤
      (C₂ * Real.exp 2 / (2 * (Real.log 2) ^ 2)) * x := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc (⌊x / 2⌋₊ : ℝ) * (C₂ * Real.exp 2 / (Real.log 2) ^ 2)
        ≤ (x / 2) * (C₂ * Real.exp 2 / (Real.log 2) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = (C₂ * Real.exp 2 / (2 * (Real.log 2) ^ 2)) * x := by ring
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℝ) * Real.log n|
      ≤ 1 + ((⌊x⌋₊ : ℝ) +
          (∑ a ∈ Finset.Icc 1 ⌊x / Real.exp 2⌋₊,
            C₂ * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ 2) +
          (∑ _a ∈ Finset.Icc 1 ⌊x / 2⌋₊, C₂ * Real.exp 2 / (Real.log 2) ^ 2)) :=
        hL_abs.trans (add_le_add le_rfl hsum_bd)
    _ ≤ x + (x + (3 / 4 : ℝ) * C₂ * x + (C₂ * Real.exp 2 / (2 * (Real.log 2) ^ 2)) * x) :=
        add_le_add hx (add_le_add (add_le_add (Nat.floor_le (zero_le_one.trans hx)) hreg1) hreg2)
    _ = C * x := by dsimp only [C]; ring

private lemma sum_Icc_abel_log_inv {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N,
      ((∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) -
        ∑ k ∈ Finset.Icc 1 (n - 1), (moebius k : ℝ) * Real.log k) * (Real.log (n : ℝ))⁻¹ =
      (∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k) * (Real.log (N : ℝ))⁻¹ +
        ∑ n ∈ Finset.Ico 2 N,
          (∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) *
            ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm]
    simp only [Nat.add_sub_cancel]
    ring

private lemma mertensSum_eq_abel_sum_Ico {N : ℕ} (hN : 2 ≤ N) :
    mertensSum (N : ℝ) = 1 +
      (∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k) / Real.log (N : ℝ) +
      ∑ n ∈ Finset.Ico 2 N,
        (∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) *
          ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) := by
  have h1 : mertensSum (N : ℝ) =
      1 + ∑ n ∈ Finset.Icc 2 N, (moebius n : ℝ) := by
    rw [mertensSum_natCast, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N + 1), Finset.Ico_add_one_right_eq_Icc]
    simp
  have h2 : ∑ n ∈ Finset.Icc 2 N, (moebius n : ℝ) =
      ∑ n ∈ Finset.Icc 2 N,
        ((∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) -
          ∑ k ∈ Finset.Icc 1 (n - 1), (moebius k : ℝ) * Real.log k) *
          (Real.log (n : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hstep : ∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k =
        (∑ k ∈ Finset.Icc 1 (n - 1), (moebius k : ℝ) * Real.log k) +
          (moebius n : ℝ) * Real.log n := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hstep, add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hlog_pos.ne', mul_one]
  rw [h1, h2, sum_Icc_abel_log_inv hN, div_eq_mul_inv, add_assoc]

private lemma mul_inv_log_sub_inv_log_succ_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) ≤
      1 / (Real.log (n : ℝ)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
  have hlog_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (n : ℝ)⁻¹ := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have harg : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + (n : ℝ)⁻¹ := by
      push_cast
      field_simp [hn_pos.ne']
    rw [harg]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (n : ℝ)⁻¹)
    linarith
  have hsub_eq : (Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ =
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
        (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
    field_simp [hlogn_pos.ne', hlogn1_pos.ne']
  rw [hsub_eq]
  calc (n : ℝ) * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
      ≤ (n : ℝ) * ((n : ℝ)⁻¹ / (Real.log (n : ℝ)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
        refine div_le_div₀ (inv_nonneg.mpr hn_pos.le) hlog_diff (pow_pos hlogn_pos 2) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left hlog_le hlogn_pos.le
    _ = 1 / (Real.log (n : ℝ)) ^ 2 := by
        rw [← mul_div_assoc, mul_inv_cancel₀ hn_pos.ne']

private lemma sqrt_le_two_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    Real.sqrt x ≤ 2 * (x / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  rw [Real.log_sqrt hx_pos.le] at hlog_sqrt
  have hmul : Real.sqrt x * Real.log x ≤ 2 * x := by
    calc Real.sqrt x * Real.log x
        ≤ Real.sqrt x * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left (by linarith) hsqrt_pos.le
      _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt hx_pos.le]
  rw [← mul_div_assoc, le_div_iff₀ hlogx_pos]
  exact hmul

private lemma sum_Ico_inv_log_sq_le_card_mul (a b : ℕ) :
    ∑ n ∈ Finset.Ico a b, 1 / (Real.log (n : ℝ)) ^ 2 ≤
      ((Finset.Ico a b).card : ℝ) * (1 / (Real.log 2) ^ 2) := by
  calc ∑ n ∈ Finset.Ico a b, 1 / (Real.log (n : ℝ)) ^ 2
      ≤ ∑ _n ∈ Finset.Ico a b, 1 / (Real.log 2) ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rcases le_or_gt 2 n with h2n | hn2
        · have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast h2n)
          gcongr
        · have hn01 : n = 0 ∨ n = 1 := by omega
          rcases hn01 with rfl | rfl
          · simp only [CharP.cast_eq_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, div_zero]
            positivity
          · simp only [Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, div_zero]
            positivity
    _ = ((Finset.Ico a b).card : ℝ) * (1 / (Real.log 2) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma sum_Ico_inv_log_sq_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Ico 2 ⌊x⌋₊, 1 / (Real.log (n : ℝ)) ^ 2 ≤
      (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) := by
  let N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le_x : Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  have hone_le : 1 ≤ x / Real.log x := (one_le_div hlogx_pos).mpr hlogx_le_x
  by_cases hN4 : N < 4
  · have hcard : (Finset.Ico 2 N).card ≤ 1 := by
      rw [Nat.card_Ico]
      omega
    calc ∑ n ∈ Finset.Ico 2 N, 1 / (Real.log (n : ℝ)) ^ 2
        ≤ ((Finset.Ico 2 N).card : ℝ) * (1 / (Real.log 2) ^ 2) :=
          sum_Ico_inv_log_sq_le_card_mul 2 N
      _ ≤ 1 * (1 / (Real.log 2) ^ 2) := by
          gcongr
          exact_mod_cast hcard
      _ ≤ (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) := by
          calc 1 * (1 / (Real.log 2) ^ 2)
              ≤ (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * 1 := by
                have h16 : 0 ≤ 16 / Real.log 2 := by positivity
                have h2 : 1 / (Real.log 2) ^ 2 ≤ 2 / (Real.log 2) ^ 2 := by gcongr; norm_num
                linarith
            _ ≤ (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) :=
                mul_le_mul_of_nonneg_left hone_le (by positivity)
  · have hN_ge4 : 4 ≤ N := le_of_not_gt hN4
    let K : ℕ := Nat.sqrt N
    have hK_ge2 : 2 ≤ K := Nat.le_sqrt.mpr (by omega)
    have hK_sq_le : K ^ 2 ≤ N := by
      simpa only [sq] using Nat.sqrt_le' N
    have hK_le_N : K ≤ N := le_trans (Nat.le_mul_self K) (by simpa only [sq] using hK_sq_le)
    rw [← Finset.sum_Ico_consecutive (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ 2) hK_ge2 hK_le_N]
    -- Step 1: Bound the lower range `2 ≤ n < √N` using `K ≤ √x ≤ 2 x / log x`.
    have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      have hK_sq_real : (K : ℝ) ^ 2 ≤ (N : ℝ) := by
        simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hK_sq_le
      exact hK_sq_real.trans (Nat.floor_le (by linarith))
    have hlo : ∑ n ∈ Finset.Ico 2 K, 1 / (Real.log (n : ℝ)) ^ 2 ≤
        (2 / (Real.log 2) ^ 2) * (x / Real.log x) := by
      calc ∑ n ∈ Finset.Ico 2 K, 1 / (Real.log (n : ℝ)) ^ 2
          ≤ ((Finset.Ico 2 K).card : ℝ) * (1 / (Real.log 2) ^ 2) :=
            sum_Ico_inv_log_sq_le_card_mul 2 K
        _ ≤ (K : ℝ) * (1 / (Real.log 2) ^ 2) := by
            rw [Nat.card_Ico]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Nat.sub_le K 2
        _ ≤ (2 * (x / Real.log x)) * (1 / (Real.log 2) ^ 2) :=
            mul_le_mul_of_nonneg_right (hK_le_sqrt.trans (sqrt_le_two_mul_div_log hx))
              (by positivity)
        _ = (2 / (Real.log 2) ^ 2) * (x / Real.log x) := by ring
    -- Step 2: Bound the upper range `√N ≤ n < N` using `log n ≥ log K ≥ (log x) / 4`.
    have hx_lt_K4 : x ≤ (K : ℝ) ^ 4 := by
      have hN_lt : N < (K + 1) ^ 2 := by
        simpa only [sq] using Nat.lt_succ_sqrt' N
      have hK1_le : K + 1 ≤ K ^ 2 := by
        calc K + 1 ≤ K + K := Nat.add_le_add_left (by omega) K
          _ = 2 * K := by ring
          _ ≤ K * K := Nat.mul_le_mul_right K hK_ge2
          _ = K ^ 2 := (sq K).symm
      have hN1_le_K4 : N + 1 ≤ K ^ 4 := by
        calc N + 1 ≤ (K + 1) ^ 2 := hN_lt
          _ ≤ (K ^ 2) ^ 2 := Nat.pow_le_pow_left hK1_le 2
          _ = K ^ 4 := by ring
      have hx_lt : x ≤ ((N + 1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le
      exact hx_lt.trans (by exact_mod_cast hN1_le_K4)
    have hlogK_ge : Real.log x / 4 ≤ Real.log (K : ℝ) := by
      have hlog_le : Real.log x ≤ Real.log ((K : ℝ) ^ 4) :=
        Real.log_le_log (by linarith) hx_lt_K4
      rw [Real.log_pow] at hlog_le
      norm_num at hlog_le
      linarith
    have hhi : ∑ n ∈ Finset.Ico K N, 1 / (Real.log (n : ℝ)) ^ 2 ≤
        (16 / Real.log 2) * (x / Real.log x) := by
      have hterm_bd : ∀ n ∈ Finset.Ico K N,
          1 / (Real.log (n : ℝ)) ^ 2 ≤ 16 / (Real.log x) ^ 2 := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) (by exact_mod_cast hn.1)
        have hlogn_ge : Real.log x / 4 ≤ Real.log (n : ℝ) := hlogK_ge.trans hlogK_le
        calc 1 / (Real.log (n : ℝ)) ^ 2
            ≤ 1 / (Real.log x / 4) ^ 2 := by gcongr
          _ = 16 / (Real.log x) ^ 2 := by ring
      calc ∑ n ∈ Finset.Ico K N, 1 / (Real.log (n : ℝ)) ^ 2
          ≤ ∑ _n ∈ Finset.Ico K N, 16 / (Real.log x) ^ 2 := Finset.sum_le_sum hterm_bd
        _ ≤ x * (16 / (Real.log x) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le N K)).trans (Nat.floor_le (by linarith))
        _ = (16 / Real.log x) * (x / Real.log x) := by
            rw [sq]; field_simp [hlogx_pos.ne']
        _ ≤ (16 / Real.log 2) * (x / Real.log x) := by gcongr
    calc (∑ n ∈ Finset.Ico 2 K, 1 / (Real.log (n : ℝ)) ^ 2) +
          (∑ n ∈ Finset.Ico K N, 1 / (Real.log (n : ℝ)) ^ 2)
        ≤ (2 / (Real.log 2) ^ 2) * (x / Real.log x) + (16 / Real.log 2) * (x / Real.log x) :=
          add_le_add hlo hhi
      _ = (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) := by ring

/-- **Logarithmic Mertens bound**: there exists a constant $C > 0$ such that
$|M(x)| \le C \cdot x / \log x$ for all real $x \ge 2$. -/
theorem exists_abs_mertensSum_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |mertensSum x| ≤ C * (x / Real.log x) := by
  obtain ⟨C₁, hC₁_pos, hL⟩ := exists_abs_sum_Icc_moebius_mul_log_le
  let C : ℝ := 1 + 2 * C₁ + C₁ * (2 / (Real.log 2) ^ 2 + 16 / Real.log 2)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  let N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogx_le_x : Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  have hone_le : 1 ≤ x / Real.log x := (one_le_div hlogx_pos).mpr hlogx_le_x
  -- Step 1: Apply discrete Abel summation on `M(x) = M(N)`.
  have hM_eq : mertensSum x = mertensSum (N : ℝ) := mertensSum_eq_mertensSum_floor x
  rw [hM_eq, mertensSum_eq_abel_sum_Ico hN2]
  have htri : |1 + (∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k) / Real.log (N : ℝ) +
        ∑ n ∈ Finset.Ico 2 N,
          (∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) *
            ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)| ≤
      1 + |(∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k) / Real.log (N : ℝ)| +
        ∑ n ∈ Finset.Ico 2 N,
          |(∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) *
            ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _))
    simpa only [abs_one] using abs_add_le (1 : ℝ) _
  -- Step 2: Bound the boundary term `L(N) / log N` via `log N ≥ (log x) / 2`.
  have hx_lt_N2 : x ≤ (N : ℝ) ^ 2 := by
    have hN1_le : N + 1 ≤ N ^ 2 := by
      calc N + 1 ≤ N + N := Nat.add_le_add_left (by omega) N
        _ = 2 * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right N hN2
        _ = N ^ 2 := (sq N).symm
    have hx_lt : x ≤ ((N + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le
    exact hx_lt.trans (by exact_mod_cast hN1_le)
  have hlogN_ge : Real.log x / 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by linarith) hx_lt_N2
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hbd_boundary :
      |(∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k) / Real.log (N : ℝ)| ≤
        (2 * C₁) * (x / Real.log x) := by
    rw [abs_div, abs_of_pos hlogN_pos]
    have hLN : |∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k| ≤ C₁ * (N : ℝ) := by
      simpa only [Nat.floor_natCast] using hL (N : ℝ) (by exact_mod_cast (by omega : 1 ≤ N))
    calc |∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k| / Real.log (N : ℝ)
        ≤ (C₁ * (N : ℝ)) / (Real.log x / 2) :=
          div_le_div₀ (by positivity) hLN (div_pos hlogx_pos two_pos) hlogN_ge
      _ ≤ (C₁ * x) / (Real.log x / 2) := by
          gcongr
          exact Nat.floor_le (by linarith)
      _ = (2 * C₁) * (x / Real.log x) := by ring
  -- Step 3: Bound the Abel sum using `n * (1/log n - 1/log(n+1)) ≤ 1/(log n)^2`.
  have hbd_sum :
      ∑ n ∈ Finset.Ico 2 N,
        |(∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) *
          ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)| ≤
        C₁ * (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) := by
    calc ∑ n ∈ Finset.Ico 2 N,
          |(∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) *
            ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)|
        ≤ ∑ n ∈ Finset.Ico 2 N, C₁ * (1 / (Real.log (n : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n)
          have hlogn_pos : 0 < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
          have hdiff_nn : 0 ≤ (Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ :=
            sub_nonneg.mpr ((inv_le_inv₀ hlogn1_pos hlogn_pos).mpr hlog_le)
          have hLn : |∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k| ≤ C₁ * (n : ℝ) := by
            simpa only [Nat.floor_natCast] using hL (n : ℝ) (by exact_mod_cast (by omega : 1 ≤ n))
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          calc |∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k| *
                ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)
              ≤ (C₁ * (n : ℝ)) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_right hLn hdiff_nn
            _ = C₁ * ((n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)) := by
                ring
            _ ≤ C₁ * (1 / (Real.log (n : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_inv_log_sub_inv_log_succ_le hn.1) hC₁_pos.le
      _ = C₁ * ∑ n ∈ Finset.Ico 2 N, 1 / (Real.log (n : ℝ)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C₁ * ((2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_log_sq_le hx) hC₁_pos.le
      _ = C₁ * (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) := by ring
  calc |1 + (∑ k ∈ Finset.Icc 1 N, (moebius k : ℝ) * Real.log k) / Real.log (N : ℝ) +
          ∑ n ∈ Finset.Ico 2 N,
            (∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ) * Real.log k) *
              ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)|
      ≤ 1 + (2 * C₁) * (x / Real.log x) +
          C₁ * (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) :=
        htri.trans (add_le_add (add_le_add le_rfl hbd_boundary) hbd_sum)
    _ ≤ (x / Real.log x) + (2 * C₁) * (x / Real.log x) +
          C₁ * (2 / (Real.log 2) ^ 2 + 16 / Real.log 2) * (x / Real.log x) := by linarith
    _ = C * (x / Real.log x) := by dsimp only [C]; ring

/-- Asymptotic logarithmic Mertens bound: $M(x) = O(x / \log x)$ as $x \to \infty$. -/
theorem isBigO_mertensSum_div_log :
    mertensSum =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
  obtain ⟨C, _, hC⟩ := exists_abs_mertensSum_le_div_log
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hlogx_pos.le)]
  exact hC x hx

end MertensLogBound

end PaperLib.ArithmeticFunction
