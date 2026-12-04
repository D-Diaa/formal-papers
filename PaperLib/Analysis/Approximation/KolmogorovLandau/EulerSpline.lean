/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.KolmogorovLandau.Favard
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Periodic Euler Splines

This module constructs the `2π`-periodic Euler splines `PaperLib.Real.eulerSpline n` (`n : ℕ`),
establishes their piecewise affine base forms (`eulerSpline_zero`, `eulerSpline_one`), integral
recursion (`eulerSpline_succ`), Fourier series representation for `n ≥ 1`, `2π`-periodicity and
`π`-antiperiodicity, `C^(n - 1)` smoothness and derivative recurrences, exact nodal values at `0`,
`π / 2`, and `π`, strict monotonicity on every half-period lap, and the sharp uniform bound
`|eulerSpline n x| ≤ favardConst n`, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Real.eulerSpline`: the periodic Euler spline of order `n`.

## Main results

* `PaperLib.Real.eulerSpline_zero`, `PaperLib.Real.eulerSpline_one`,
  `PaperLib.Real.eulerSpline_succ`: base definitions and integral recursion for `eulerSpline`.
* `PaperLib.Real.eulerSpline_one_of_mem_Icc_zero_pi`,
  `PaperLib.Real.eulerSpline_one_of_mem_Icc_pi_two_pi`,
  `PaperLib.Real.hasDerivAt_eulerSpline_one_Ioo`: explicit affine formulas and piecewise slopes for
  `eulerSpline 1`.
* `PaperLib.Real.continuous_eulerSpline`, `PaperLib.Real.eulerSpline_add_pi`,
  `PaperLib.Real.eulerSpline_add_int_mul_pi`, `PaperLib.Real.eulerSpline_periodic`: continuity,
  antiperiodicity, half-period shifts, and periodicity.
* `PaperLib.Real.hasDerivAt_eulerSpline_succ`, `PaperLib.Real.deriv_eulerSpline_succ`,
  `PaperLib.Real.iteratedDeriv_eulerSpline`, `PaperLib.Real.contDiff_eulerSpline`: derivative
  recurrence and regularity.
* `PaperLib.Real.eulerSpline_odd_pi`, `PaperLib.Real.eulerSpline_odd_pi_div_two`,
  `PaperLib.Real.eulerSpline_even_pi_div_two`, `PaperLib.Real.eulerSpline_even_zero`,
  `PaperLib.Real.exists_eulerSpline_neg_favard_anchor`: exact nodal values and extrema attainment.
* `PaperLib.Real.abs_eulerSpline_le_favardConst`,
  `PaperLib.Real.strictMonoOn_eulerSpline_odd_Icc`,
  `PaperLib.Real.strictMonoOn_eulerSpline_even_Icc`: uniform Favard bound and half-period strict
  monotonicity.

## References

* N. P. Korneichuk, *Exact Constants in Approximation Theory*, Cambridge University Press, 1991,
  doi:10.1017/cbo9781107325791.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer-Verlag, Berlin, 1993,
  doi:10.1007/978-3-662-02888-9.
* D. S. Mitrinović, J. E. Pečarić, and A. M. Fink, *Inequalities Involving Functions and Their
  Integrals and Derivatives*, Kluwer Academic Publishers, Dordrecht, 1991,
  doi:10.1007/978-94-011-3562-7.
* A. S. Cavaretta, *An Elementary Proof of Kolmogorov's Theorem*, The American Mathematical
  Monthly (1974), doi:10.1080/00029890.1974.11993590.
* I. J. Schoenberg, *The Elementary Cases of Landau's Problem of Inequalities Between
  Derivatives*, The American Mathematical Monthly (1973), doi:10.1080/00029890.1973.11993247.
* S. B. Stechkin, *Inequalities between the upper bounds of the derivatives of an arbitrary
  function on the half-line*, Mathematical Notes of the Academy of Sciences of the USSR (1967),
  doi:10.1007/bf01093072.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Interval

namespace PaperLib.Real

open scoped _root_.Real

/-- The periodic Euler spline of order `n : ℕ`.
- `eulerSpline 0` is the `2π`-periodic unit square wave (`1` on `[0, π)`, `-1` on `[π, 2π)`).
- `eulerSpline 1` is the `2π`-periodic triangle wave (`x - π/2` on `[0, π]`, `3π/2 - x` on
  `[π, 2π]`).
- For `n ≥ 1`, `eulerSpline (n + 1)` is the zero-mean periodic antiderivative of `eulerSpline n`:
  `(∫ t in (0 : ℝ)..x, eulerSpline n t) - (1 / 2) * ∫ t in (0 : ℝ)..π, eulerSpline n t`. -/
@[expose] def eulerSpline : ℕ → ℝ → ℝ
  | 0, x => if x - (2 * π) * ↑⌊x / (2 * π)⌋ < π then 1 else -1
  | 1, x => let y := x - (2 * π) * ↑⌊x / (2 * π)⌋; if y ≤ π then y - π / 2 else 3 * π / 2 - y
  | n + 2, x => (∫ t in (0 : ℝ)..x, eulerSpline (n + 1) t) -
      (1 / 2) * ∫ t in (0 : ℝ)..π, eulerSpline (n + 1) t

/-- Definitional evaluation of `eulerSpline 0`. -/
theorem eulerSpline_zero (x : ℝ) :
    eulerSpline 0 x = if x - (2 * π) * ↑⌊x / (2 * π)⌋ < π then 1 else -1 := rfl

/-- Definitional evaluation of `eulerSpline 1`. -/
theorem eulerSpline_one (x : ℝ) :
    eulerSpline 1 x =
      let y := x - (2 * π) * ↑⌊x / (2 * π)⌋
      if y ≤ π then y - π / 2 else 3 * π / 2 - y := rfl

/-- Integral recursion `eulerSpline (n + 1)` for `1 ≤ n`. -/
theorem eulerSpline_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    eulerSpline (n + 1) x = (∫ t in (0 : ℝ)..x, eulerSpline n t) -
      (1 / 2) * ∫ t in (0 : ℝ)..π, eulerSpline n t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

private lemma summable_one_div_two_mul_add_one_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable fun r : ℕ ↦ (1 : ℝ) / (2 * (r : ℝ) + 1) ^ p := by
  have hcomp : Summable fun r : ℕ ↦ (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ p :=
    (Real.summable_one_div_nat_pow.mpr (by omega)).comp_injective
      fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  exact hcomp.congr fun r ↦ by push_cast; rfl

private lemma wrap_two_pi_add_two_pi (x : ℝ) :
    (x + 2 * π) - (2 * π) * ↑⌊(x + 2 * π) / (2 * π)⌋ = x - (2 * π) * ↑⌊x / (2 * π)⌋ := by
  rw [add_div, div_self (by positivity : (2 * π) ≠ 0), Int.floor_add_one]; push_cast; ring

private lemma wrap_two_pi_mem_Ico (x : ℝ) :
    x - (2 * π) * ↑⌊x / (2 * π)⌋ ∈ Set.Ico 0 (2 * π) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  exact ⟨by linarith [(le_div_iff₀' h2pi).mp (Int.floor_le (x / (2 * π)))],
    by linarith [(div_lt_iff₀' h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]⟩

private lemma wrap_two_pi_eq_self {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * π)) :
    x - (2 * π) * ↑⌊x / (2 * π)⌋ = x := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  simp [Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx.1 h2pi.le, (div_lt_one h2pi).mpr hx.2⟩]

private lemma eulerSpline_zero_periodic : Function.Periodic (eulerSpline 0) (2 * π) := fun x ↦ by
  simp only [eulerSpline_zero, wrap_two_pi_add_two_pi]

private lemma eulerSpline_one_periodic : Function.Periodic (eulerSpline 1) (2 * π) := fun x ↦ by
  simp only [eulerSpline_one, wrap_two_pi_add_two_pi]

private lemma periodic_wrap_eq {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (x : ℝ) :
    f x = f (x - (2 * π) * ↑⌊x / (2 * π)⌋) := by
  simpa only [mul_comm (2 * π)] using (hf.sub_int_mul_eq (x := x) ⌊x / (2 * π)⌋).symm

private lemma eulerSpline_zero_add_pi (x : ℝ) : eulerSpline 0 (x + π) = -eulerSpline 0 x := by
  set y : ℝ := x - (2 * π) * ↑⌊x / (2 * π)⌋
  have hy : y ∈ Set.Ico 0 (2 * π) := wrap_two_pi_mem_Ico x
  have hxpi_eq : eulerSpline 0 (x + π) = eulerSpline 0 (y + π) := by
    simpa only [y, add_sub_right_comm, mul_comm (2 * π)] using
      (eulerSpline_zero_periodic.sub_int_mul_eq (x := x + π) ⌊x / (2 * π)⌋).symm
  rw [periodic_wrap_eq eulerSpline_zero_periodic x, hxpi_eq]
  rcases lt_or_ge y π with hlt | hge
  · have hy2 : y + π ∈ Set.Ico 0 (2 * π) := ⟨by linarith [hy.1, _root_.Real.pi_pos], by linarith⟩
    rw [eulerSpline_zero, wrap_two_pi_eq_self hy2, eulerSpline_zero, wrap_two_pi_eq_self hy]
    split_ifs <;> first | norm_num; done | linarith [hy.1, hy.2]
  · have hy2 : y - π ∈ Set.Ico 0 (2 * π) := ⟨by linarith, by linarith [hy.2, _root_.Real.pi_pos]⟩
    rw [show y + π = (y - π) + 2 * π by ring, eulerSpline_zero_periodic,
      eulerSpline_zero, wrap_two_pi_eq_self hy2, eulerSpline_zero, wrap_two_pi_eq_self hy]
    split_ifs <;> first | norm_num; done | linarith [hy.1, hy.2]

/-- On `[0, π]`, `eulerSpline 1 x = x - π / 2`. -/
theorem eulerSpline_one_of_mem_Icc_zero_pi {x : ℝ} (hx : x ∈ Set.Icc 0 π) :
    eulerSpline 1 x = x - π / 2 := by
  simp [eulerSpline_one, wrap_two_pi_eq_self
    ⟨hx.1, hx.2.trans_lt (by linarith [_root_.Real.pi_pos])⟩, hx.2]

/-- On `[π, 2 * π]`, `eulerSpline 1 x = 3 * π / 2 - x`. -/
theorem eulerSpline_one_of_mem_Icc_pi_two_pi {x : ℝ} (hx : x ∈ Set.Icc π (2 * π)) :
    eulerSpline 1 x = 3 * π / 2 - x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hfl : ⌊(2 * π) / (2 * π)⌋ = 1 := by rw [div_self (by positivity)]; simp
    simp only [eulerSpline_one, hfl, Int.cast_one, mul_one, sub_self, _root_.Real.pi_nonneg,
      ↓reduceIte]
    ring
  · rw [eulerSpline_one, wrap_two_pi_eq_self ⟨_root_.Real.pi_nonneg.trans hx.1, hlt⟩]
    rcases eq_or_lt_of_le hx.1 with rfl | hpi_lt
    · simp only [le_refl, ↓reduceIte]; ring
    · simp [not_le.mpr hpi_lt]

private lemma eulerSpline_one_add_pi (x : ℝ) : eulerSpline 1 (x + π) = -eulerSpline 1 x := by
  set y : ℝ := x - (2 * π) * ↑⌊x / (2 * π)⌋
  have hy : y ∈ Set.Ico 0 (2 * π) := wrap_two_pi_mem_Ico x
  have hxpi_eq : eulerSpline 1 (x + π) = eulerSpline 1 (y + π) := by
    simpa only [y, add_sub_right_comm, mul_comm (2 * π)] using
      (eulerSpline_one_periodic.sub_int_mul_eq (x := x + π) ⌊x / (2 * π)⌋).symm
  rw [periodic_wrap_eq eulerSpline_one_periodic x, hxpi_eq]
  rcases le_or_gt y π with hle | hgt
  · rw [eulerSpline_one_of_mem_Icc_zero_pi ⟨hy.1, hle⟩,
      eulerSpline_one_of_mem_Icc_pi_two_pi ⟨by linarith [hy.1], by linarith⟩]; ring
  · rw [show y + π = (y - π) + 2 * π by ring, eulerSpline_one_periodic,
      eulerSpline_one_of_mem_Icc_pi_two_pi ⟨hgt.le, hy.2.le⟩,
      eulerSpline_one_of_mem_Icc_zero_pi ⟨by linarith, by linarith [hy.2]⟩]; ring

private def eulerFourierTerm : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, x, r =>
    if Even n then (-1 : ℝ) ^ (n / 2 + 1) * (4 / π) *
      (_root_.Real.cos ((2 * (r : ℝ) + 1) * x) / (2 * (r : ℝ) + 1) ^ (n + 2))
    else (-1 : ℝ) ^ ((n - 1) / 2 + 1) * (4 / π) *
      (_root_.Real.sin ((2 * (r : ℝ) + 1) * x) / (2 * (r : ℝ) + 1) ^ (n + 2))

private def eulerFourierSeries (n : ℕ) (x : ℝ) : ℝ := ∑' r : ℕ, eulerFourierTerm n x r

private lemma eulerFourierTerm_odd (m : ℕ) (x : ℝ) (r : ℕ) :
    eulerFourierTerm (2 * m + 1) x r = (-1 : ℝ) ^ (m + 1) * (4 / π) *
      (_root_.Real.cos ((2 * (r : ℝ) + 1) * x) / (2 * (r : ℝ) + 1) ^ (2 * m + 2)) := by
  simp [eulerFourierTerm]

private lemma eulerFourierTerm_even (m : ℕ) (x : ℝ) (r : ℕ) :
    eulerFourierTerm (2 * m + 2) x r = (-1 : ℝ) ^ (m + 1) * (4 / π) *
      (_root_.Real.sin ((2 * (r : ℝ) + 1) * x) / (2 * (r : ℝ) + 1) ^ (2 * m + 3)) := by
  simp [eulerFourierTerm]

private lemma norm_eulerFourierTerm_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (r : ℕ) :
    ‖eulerFourierTerm n x r‖ ≤ (4 / π) * (1 / (2 * (r : ℝ) + 1) ^ (n + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpi : 0 ≤ 4 / π := (div_pos (by norm_num) _root_.Real.pi_pos).le
  have hden : (0 : ℝ) ≤ (2 * (r : ℝ) + 1) := by positivity
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [eulerFourierTerm_odd, _root_.Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg hpi, abs_div, abs_of_nonneg (pow_nonneg hden _), mul_comm 2 m]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (_root_.Real.abs_cos_le_one _) (pow_nonneg hden _)) hpi
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, eulerFourierTerm_even, _root_.Real.norm_eq_abs,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpi, abs_div,
      abs_of_nonneg (pow_nonneg hden _), show 2 * m + 2 + 1 = 2 * m + 3 by omega]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (_root_.Real.abs_sin_le_one _) (pow_nonneg hden _)) hpi

private lemma summable_eulerFourierBound {p : ℕ} (hp : 2 ≤ p) :
    Summable fun r : ℕ ↦ (4 / π) * (1 / (2 * (r : ℝ) + 1) ^ p) :=
  (summable_one_div_two_mul_add_one_pow hp).mul_left (4 / π)

private lemma continuous_eulerFourierSeries {n : ℕ} (hn : 1 ≤ n) :
    Continuous (eulerFourierSeries n) := by
  refine continuous_tsum ?_ (summable_eulerFourierBound (by omega : 2 ≤ n + 1))
    (fun r x ↦ norm_eulerFourierTerm_le hn x r)
  intro r; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp_rw [eulerFourierTerm_odd]; fun_prop
  · simp_rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, eulerFourierTerm_even]; fun_prop

private lemma eulerFourierSeries_add_pi {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    eulerFourierSeries n (x + π) = -eulerFourierSeries n x := by
  rw [eulerFourierSeries, eulerFourierSeries, ← tsum_neg]; refine tsum_congr fun r ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have harg : (2 * (r : ℝ) + 1) * (x + π) = ((2 * (r : ℝ) + 1) * x + π) + (2 * r : ℕ) * π := by
    push_cast; ring
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp only [eulerFourierTerm_odd, harg, _root_.Real.cos_add_nat_mul_pi,
      (even_two.mul_right r).neg_one_pow, one_mul, _root_.Real.cos_add_pi]; ring
  · simp only [show 2 * m + 1 + 1 = 2 * m + 2 by omega, eulerFourierTerm_even, harg,
      _root_.Real.sin_add_nat_mul_pi, (even_two.mul_right r).neg_one_pow, one_mul,
      _root_.Real.sin_add_pi]
    ring

private lemma eulerFourierSeries_periodic {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (eulerFourierSeries n) (2 * π) := fun x ↦ by
  rw [show x + 2 * π = (x + π) + π by ring, eulerFourierSeries_add_pi hn,
    eulerFourierSeries_add_pi hn, neg_neg]

private lemma hasDerivAt_eulerFourierSeries_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (eulerFourierSeries (n + 1)) (eulerFourierSeries n x) x := by
  have hd : ∀ r : ℕ, ∀ y : ℝ,
      HasDerivAt (fun z ↦ eulerFourierTerm (n + 1) z r) (eulerFourierTerm n y r) y := by
    intro r y; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    have harg : HasDerivAt (fun z : ℝ ↦ (2 * (r : ℝ) + 1) * z) (2 * (r : ℝ) + 1) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * (r : ℝ) + 1)
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp only [show 2 * m + 1 + 1 = 2 * m + 2 by omega, eulerFourierTerm_even,
        eulerFourierTerm_odd]
      refine ((((_root_.Real.hasDerivAt_sin _).comp y harg).div_const _).const_mul _).congr_deriv
        ?_
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ]; field_simp [hne]; ring
    · simp only [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega,
        show 2 * m + 1 + 1 = 2 * m + 2 by omega, eulerFourierTerm_odd, eulerFourierTerm_even]
      refine ((((_root_.Real.hasDerivAt_cos _).comp y harg).div_const _).const_mul _).congr_deriv
        ?_
      rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by omega, pow_succ, pow_succ (-1 : ℝ)]
      field_simp [hne]; ring
  exact hasDerivAt_tsum (summable_eulerFourierBound (by omega : 2 ≤ n + 1)) hd
    (fun r y ↦ norm_eulerFourierTerm_le hn y r)
    (Summable.of_norm_bounded (summable_eulerFourierBound (by omega : 2 ≤ n + 1 + 1))
      (norm_eulerFourierTerm_le (by omega) 0)) x

private lemma eulerSpline_one_eq_eulerFourierSeries_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 π) :
    eulerSpline 1 x = eulerFourierSeries 1 x := by
  have hpi : 0 < π := _root_.Real.pi_pos
  set t : ℝ := x / (2 * π)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 (by positivity), (div_le_one (by positivity)).mpr (by linarith [hx.2])⟩
  have h2t : 2 * t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by linarith [ht.1], ?_⟩
    rw [show 2 * t = x / π by simp only [t]; field_simp, div_le_one hpi]; exact hx.2
  have hs1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero ht
  have hs2 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero h2t
  let g : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ (2 * 1) * _root_.Real.cos (2 * π * (n : ℝ) * t)
  have hsplit := tsum_even_add_odd (f := g)
    (hs1.summable.comp_injective fun _ _ h ↦ by omega)
    (hs1.summable.comp_injective fun _ _ h ↦ by omega)
  have heven_val : (∑' k : ℕ, g (2 * k)) =
      (1 / 4 : ℝ) *
        ∑' m : ℕ, 1 / (m : ℝ) ^ (2 * 1) * _root_.Real.cos (2 * π * (m : ℝ) * (2 * t)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; simp only [g]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · push_cast; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      rw [show 2 * π * (2 * (k : ℝ)) * t = 2 * π * (k : ℝ) * (2 * t) by ring]; field_simp; ring
  have hbern : ∀ u : ℝ, (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval u =
      u ^ 2 - u + 6⁻¹ := fun u ↦ bernoulliFun_two u
  have hval1 : (∑' n : ℕ, g n) = π ^ 2 * (t ^ 2 - t + 6⁻¹) := by
    rw [hs1.tsum_eq, hbern t]; simp only [Nat.factorial]; ring
  have hval2 : (∑' m : ℕ, 1 / (m : ℝ) ^ (2 * 1) * _root_.Real.cos (2 * π * (m : ℝ) * (2 * t))) =
      π ^ 2 * ((2 * t) ^ 2 - (2 * t) + 6⁻¹) := by
    rw [hs2.tsum_eq, hbern (2 * t)]; simp only [Nat.factorial]; ring
  have hodd_val : (∑' r : ℕ, g (2 * r + 1)) = π ^ 2 * (1 / 8 - t / 2) := by
    have hsum_eq := hsplit.trans hval1; rw [heven_val, hval2] at hsum_eq; linarith
  have hser : eulerFourierSeries 1 x = -(4 / π) * ∑' r : ℕ, g (2 * r + 1) := by
    rw [eulerFourierSeries, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    have h0 := eulerFourierTerm_odd 0 x r; simp only [mul_zero, zero_add] at h0; rw [h0]
    simp only [g, pow_one, show 2 * (1 : ℕ) = 2 by rfl]
    have harg : 2 * π * ((2 * r + 1 : ℕ) : ℝ) * t = (2 * (r : ℝ) + 1) * x := by
      simp only [t]; push_cast; field_simp [hpi.ne']
    rw [harg]; push_cast; ring
  have hxt : x = 2 * π * t := by simp only [t]; field_simp [hpi.ne']
  rw [eulerSpline_one_of_mem_Icc_zero_pi hx, hser, hodd_val, hxt]; field_simp [hpi.ne']; ring

private lemma eulerSpline_eq_eulerFourierSeries {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    eulerSpline n x = eulerFourierSeries n x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    set y : ℝ := x - (2 * π) * ↑⌊x / (2 * π)⌋
    have hy : y ∈ Set.Ico 0 (2 * π) := wrap_two_pi_mem_Ico x
    rw [periodic_wrap_eq eulerSpline_one_periodic x,
      periodic_wrap_eq (eulerFourierSeries_periodic le_rfl) x]
    change eulerSpline 1 y = eulerFourierSeries 1 y
    rcases le_or_gt y π with hle | hgt
    · exact eulerSpline_one_eq_eulerFourierSeries_Icc ⟨hy.1, hle⟩
    · rw [show y = (y - π) + π by ring, eulerSpline_one_add_pi,
        eulerFourierSeries_add_pi le_rfl,
        eulerSpline_one_eq_eulerFourierSeries_Icc ⟨by linarith, by linarith [hy.2]⟩]
  | succ k hk ih =>
    have hk_cont : Continuous (eulerSpline k) := by
      rw [show eulerSpline k = eulerFourierSeries k from funext ih]
      exact continuous_eulerFourierSeries hk
    have hd_sp : ∀ t : ℝ, HasDerivAt (eulerSpline (k + 1)) (eulerSpline k t) t := fun t ↦ by
      rw [show eulerSpline (k + 1) = fun u ↦ (∫ s in (0 : ℝ)..u, eulerSpline k s) -
          (1 / 2) * ∫ s in (0 : ℝ)..π, eulerSpline k s from funext (eulerSpline_succ hk)]
      exact (intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 t)
        (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt).sub_const _
    have hdiff_zero : ∀ t : ℝ,
        HasDerivAt (fun u ↦ eulerSpline (k + 1) u - eulerFourierSeries (k + 1) u) 0 t :=
      fun t ↦ ((hd_sp t).sub (ih t ▸ hasDerivAt_eulerFourierSeries_succ hk t)).congr_deriv
        (sub_self _)
    have hconst : ∀ t : ℝ, eulerSpline (k + 1) t - eulerFourierSeries (k + 1) t =
        eulerSpline (k + 1) 0 - eulerFourierSeries (k + 1) 0 :=
      fun t ↦ is_const_of_deriv_eq_zero (fun u ↦ (hdiff_zero u).differentiableAt)
        (fun u ↦ (hdiff_zero u).deriv) t 0
    have hanti_sp : ∀ t : ℝ, eulerSpline (k + 1) (t + π) = -eulerSpline (k + 1) t := fun t ↦ by
      rw [eulerSpline_succ hk, eulerSpline_succ hk]
      have hsplit : (∫ s in (0 : ℝ)..t + π, eulerSpline k s) =
          (∫ s in (0 : ℝ)..π, eulerSpline k s) + ∫ s in π..t + π, eulerSpline k s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hk_cont.intervalIntegrable 0 π) (hk_cont.intervalIntegrable π (t + π))).symm
      have hshift : (∫ s in π..t + π, eulerSpline k s) = -∫ s in (0 : ℝ)..t, eulerSpline k s := by
        rw [show ∫ s in π..t + π, eulerSpline k s = ∫ s in (0 + π)..(t + π), eulerSpline k s by
          rw [zero_add], ← intervalIntegral.integral_comp_add_right (f := eulerSpline k)]
        have hanti_k : ∀ s : ℝ, eulerSpline k (s + π) = -eulerSpline k s :=
          fun s ↦ by rw [ih (s + π), ih s]; exact eulerFourierSeries_add_pi hk s
        simp_rw [hanti_k, intervalIntegral.integral_neg]
      rw [hsplit, hshift]; ring
    have hc0 : eulerSpline (k + 1) 0 - eulerFourierSeries (k + 1) 0 = 0 := by
      have hpi := hconst π
      rw [show (π : ℝ) = 0 + π by ring, hanti_sp 0, eulerFourierSeries_add_pi (by omega) 0] at hpi
      linarith
    linarith [hconst x]

/-- Continuity of `eulerSpline n` for every `n ≥ 1`. -/
theorem continuous_eulerSpline {n : ℕ} (hn : 1 ≤ n) : Continuous (eulerSpline n) := by
  rw [show eulerSpline n = eulerFourierSeries n from funext (eulerSpline_eq_eulerFourierSeries hn)]
  exact continuous_eulerFourierSeries hn

/-- Antiperiodicity: `eulerSpline n (x + π) = -eulerSpline n x` for every `n : ℕ` and `x : ℝ`. -/
theorem eulerSpline_add_pi (n : ℕ) (x : ℝ) : eulerSpline n (x + π) = -eulerSpline n x := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact eulerSpline_zero_add_pi x
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [eulerSpline_eq_eulerFourierSeries hn1, eulerSpline_eq_eulerFourierSeries hn1]
    exact eulerFourierSeries_add_pi hn1 x

/-- Integer half-period shifts: `eulerSpline n (x + k * π) = (-1 : ℝ) ^ k * eulerSpline n x`. -/
theorem eulerSpline_add_int_mul_pi (n : ℕ) (k : ℤ) (x : ℝ) :
    eulerSpline n (x + (k : ℝ) * π) = (-1 : ℝ) ^ k * eulerSpline n x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [show x + ((i + 1 : ℤ) : ℝ) * π = (x + ((i : ℤ) : ℝ) * π) + π by push_cast; ring,
      eulerSpline_add_pi, ih, zpow_add₀ (by norm_num), zpow_one]; ring
  | pred i ih =>
    have h := eulerSpline_add_pi n (x + ((-i - 1 : ℤ) : ℝ) * π)
    rw [show x + ((-i - 1 : ℤ) : ℝ) * π + π = x + ((-i : ℤ) : ℝ) * π by push_cast; ring] at h
    rw [show eulerSpline n (x + ((-i - 1 : ℤ) : ℝ) * π) = -eulerSpline n (x + ((-i : ℤ) : ℝ) * π)
      by linarith, ih, zpow_sub₀ (by norm_num), zpow_one]; ring

/-- Periodicity: `eulerSpline n` is `2 * π`-periodic for every `n : ℕ`. -/
theorem eulerSpline_periodic (n : ℕ) : Function.Periodic (eulerSpline n) (2 * π) := fun x ↦ by
  rw [show x + 2 * π = (x + π) + π by ring, eulerSpline_add_pi, eulerSpline_add_pi, neg_neg]

/-- Open-interval differentiability of `eulerSpline 1`: on `(jπ, (j + 1)π)`, its derivative is
`(-1) ^ j`. -/
theorem hasDerivAt_eulerSpline_one_Ioo (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    HasDerivAt (eulerSpline 1) ((-1 : ℝ) ^ j) t := by
  have hev : eulerSpline 1 =ᶠ[𝓝 t] fun u ↦ (-1 : ℝ) ^ j * (u - (j : ℝ) * π - π / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hshift := eulerSpline_add_int_mul_pi 1 j (u - (j : ℝ) * π)
    rw [show u - (j : ℝ) * π + ((j : ℤ) : ℝ) * π = u by push_cast; ring] at hshift
    rw [hshift, eulerSpline_one_of_mem_Icc_zero_pi ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    norm_cast
  have hd : HasDerivAt (fun u ↦ (-1 : ℝ) ^ j * (u - (j : ℝ) * π - π / 2))
      ((-1 : ℝ) ^ j) t := by
    simpa using (((hasDerivAt_id t).sub_const ((j : ℝ) * π)).sub_const (π / 2)).const_mul
      ((-1 : ℝ) ^ j)
  exact hd.congr_of_eventuallyEq hev

/-- Derivative recurrence: for `n ≥ 1`, `eulerSpline (n + 1)` is everywhere differentiable with
derivative `eulerSpline n`. -/
theorem hasDerivAt_eulerSpline_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (eulerSpline (n + 1)) (eulerSpline n x) x := by
  rw [show eulerSpline (n + 1) = eulerFourierSeries (n + 1) from
    funext (eulerSpline_eq_eulerFourierSeries (by omega)), eulerSpline_eq_eulerFourierSeries hn]
  exact hasDerivAt_eulerFourierSeries_succ hn x

/-- Pointwise derivative `deriv (eulerSpline (n + 1)) x = eulerSpline n x` for `n ≥ 1`. -/
theorem deriv_eulerSpline_succ {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (eulerSpline (n + 1)) x = eulerSpline n x :=
  (hasDerivAt_eulerSpline_succ hn x).deriv

/-- Iterated derivative recurrence: for `k < n`, `iteratedDeriv k (eulerSpline n) x =
eulerSpline (n - k) x`. -/
theorem iteratedDeriv_eulerSpline {k n : ℕ} (hk : k < n) (x : ℝ) :
    iteratedDeriv k (eulerSpline n) x = eulerSpline (n - k) x := by
  induction k generalizing n x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (eulerSpline n) = eulerSpline (n - k) from
      funext (ih (Nat.lt_of_succ_lt hk)), show n - (k + 1) = n - k - 1 by omega]
    have hderiv := deriv_eulerSpline_succ (by omega : 1 ≤ n - k - 1) x
    rwa [show n - k - 1 + 1 = n - k by omega] at hderiv

/-- Regularity: `eulerSpline n` is `C^(n - 1)` on `ℝ` for every `n ≥ 1`. -/
theorem contDiff_eulerSpline {n : ℕ} (hn : 1 ≤ n) :
    ContDiff ℝ ((n - 1 : ℕ)) (eulerSpline n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  induction m with
  | zero => exact contDiff_zero.mpr (continuous_eulerSpline le_rfl)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 by norm_cast]
    refine contDiff_succ_iff_deriv.mpr ⟨fun x ↦
      (hasDerivAt_eulerSpline_succ (by omega : 1 ≤ m + 1) x).differentiableAt, by simp, ?_⟩
    rw [show deriv (eulerSpline (m + 1 + 1)) = eulerSpline (m + 1) from
      funext (deriv_eulerSpline_succ (by omega))]
    exact ih (by omega)

/-- Exact value of odd-order Euler splines at `π`:
`eulerSpline (2 * m + 1) π = (-1 : ℝ) ^ m * favardConst (2 * m + 1)`. -/
theorem eulerSpline_odd_pi (m : ℕ) :
    eulerSpline (2 * m + 1) π = (-1 : ℝ) ^ m * favardConst (2 * m + 1) := by
  rw [eulerSpline_eq_eulerFourierSeries (by omega), eulerFourierSeries,
    favardConst_eq_tsum (by omega)]
  have hts : (∑' r : ℕ, eulerFourierTerm (2 * m + 1) π r) = ((-1 : ℝ) ^ m * (4 / π)) *
      ∑' r : ℕ, (-1 : ℝ) ^ (r * (2 * m + 1 + 1)) / (2 * (r : ℝ) + 1) ^ (2 * m + 1 + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun r ↦ ?_; rw [eulerFourierTerm_odd]
    have hcos : _root_.Real.cos ((2 * (r : ℝ) + 1) * π) = -1 := by
      rw [show (2 * (r : ℝ) + 1) * π = π + (2 * r : ℕ) * π by push_cast; ring,
        _root_.Real.cos_add_nat_mul_pi, (even_two.mul_right r).neg_one_pow, one_mul,
        _root_.Real.cos_pi]
    have hpow : (-1 : ℝ) ^ (r * (2 * m + 1 + 1)) = 1 := by
      rw [show r * (2 * m + 1 + 1) = 2 * (r * (m + 1)) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hcos, hpow, pow_succ (-1 : ℝ) m]; ring
  rw [hts]; ring

/-- Exact midpoint vanishing of odd-order Euler splines: `eulerSpline (2 * m + 1) (π / 2) = 0`. -/
theorem eulerSpline_odd_pi_div_two (m : ℕ) : eulerSpline (2 * m + 1) (π / 2) = 0 := by
  rw [eulerSpline_eq_eulerFourierSeries (by omega), eulerFourierSeries]
  have h0 : ∀ r : ℕ, eulerFourierTerm (2 * m + 1) (π / 2) r = 0 := fun r ↦ by
    rw [eulerFourierTerm_odd, show (2 * (r : ℝ) + 1) * (π / 2) = π / 2 + (r : ℝ) * π by ring,
      _root_.Real.cos_add_nat_mul_pi, _root_.Real.cos_pi_div_two, mul_zero, zero_div, mul_zero]
  simp only [h0, tsum_zero]

/-- Exact value of even-order Euler splines at `π / 2`:
`eulerSpline (2 * m + 2) (π / 2) = (-1 : ℝ) ^ (m + 1) * favardConst (2 * m + 2)`. -/
theorem eulerSpline_even_pi_div_two (m : ℕ) :
    eulerSpline (2 * m + 2) (π / 2) = (-1 : ℝ) ^ (m + 1) * favardConst (2 * m + 2) := by
  rw [eulerSpline_eq_eulerFourierSeries (by omega), eulerFourierSeries,
    favardConst_eq_tsum (by omega)]
  have hts : (∑' r : ℕ, eulerFourierTerm (2 * m + 2) (π / 2) r) = ((-1 : ℝ) ^ (m + 1) * (4 / π)) *
      ∑' r : ℕ, (-1 : ℝ) ^ (r * (2 * m + 2 + 1)) / (2 * (r : ℝ) + 1) ^ (2 * m + 2 + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun r ↦ ?_; rw [eulerFourierTerm_even]
    have hsin : _root_.Real.sin ((2 * (r : ℝ) + 1) * (π / 2)) = (-1 : ℝ) ^ r := by
      rw [show (2 * (r : ℝ) + 1) * (π / 2) = π / 2 + (r : ℝ) * π by ring,
        _root_.Real.sin_add_nat_mul_pi, _root_.Real.sin_pi_div_two, mul_one]
    have hpow : (-1 : ℝ) ^ (r * (2 * m + 2 + 1)) = (-1 : ℝ) ^ r := by
      rw [mul_comm, pow_mul, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
        Odd.neg_one_pow (by simp)]
    rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega, hsin, hpow]
  rw [hts, mul_assoc]

/-- Exact node vanishing of even-order Euler splines: `eulerSpline (2 * m + 2) 0 = 0`. -/
theorem eulerSpline_even_zero (m : ℕ) : eulerSpline (2 * m + 2) 0 = 0 := by
  rw [eulerSpline_eq_eulerFourierSeries (by omega), eulerFourierSeries]
  have h0 : ∀ r : ℕ, eulerFourierTerm (2 * m + 2) 0 r = 0 := fun r ↦ by
    rw [eulerFourierTerm_even]; simp
  simp only [h0, tsum_zero]

/-- For every `n ≥ 1`, there exists `a : ℝ` attaining `-favardConst n`. -/
theorem exists_eulerSpline_neg_favard_anchor {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℝ, eulerSpline n a = -favardConst n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd m with hm | hm
    · exact ⟨0, by have h := eulerSpline_add_pi (2 * m + 1) 0; rw [zero_add, eulerSpline_odd_pi,
        hm.neg_one_pow, one_mul] at h; linarith⟩
    · exact ⟨π, by rw [eulerSpline_odd_pi, hm.neg_one_pow, neg_one_mul]⟩
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    rcases Nat.even_or_odd m with hm | hm
    · exact ⟨π / 2, by rw [eulerSpline_even_pi_div_two, pow_succ, hm.neg_one_pow]; ring⟩
    · exact ⟨π / 2 + π, by rw [eulerSpline_add_pi, eulerSpline_even_pi_div_two,
        pow_succ, hm.neg_one_pow]; ring⟩

private lemma eulerSpline_lap_ind (m : ℕ) :
    (StrictMonoOn (fun x ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 1) x) (Set.Icc 0 π) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) π, |eulerSpline (2 * m + 1) x| ≤ favardConst (2 * m + 1)) ∧
    ((∀ x ∈ Set.Ioo (0 : ℝ) π, (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x < 0) ∧
      StrictAntiOn (fun x ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x)
        (Set.Icc (-(π / 2)) (π / 2)) ∧
      StrictMonoOn (fun x ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x)
        (Set.Icc (π / 2) (3 * π / 2)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) π, |eulerSpline (2 * m + 2) x| ≤ favardConst (2 * m + 2)) := by
  have hodd_to_even : ∀ m : ℕ,
      StrictMonoOn (fun x ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 1) x) (Set.Icc 0 π) →
      (∀ x ∈ Set.Ioo (0 : ℝ) π, (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x < 0) ∧
        StrictAntiOn (fun x ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x)
          (Set.Icc (-(π / 2)) (π / 2)) ∧
        StrictMonoOn (fun x ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x)
          (Set.Icc (π / 2) (3 * π / 2)) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) π, |eulerSpline (2 * m + 2) x| ≤ favardConst (2 * m + 2) := by
    intro m hmono
    have hhalf0 : (-1 : ℝ) ^ m * eulerSpline (2 * m + 1) (π / 2) = 0 := by
      rw [eulerSpline_odd_pi_div_two, mul_zero]
    have hneg_Ico : ∀ x ∈ Set.Ico (0 : ℝ) (π / 2), (-1 : ℝ) ^ m * eulerSpline (2 * m + 1) x < 0 :=
      fun x hx ↦ hhalf0 ▸ hmono ⟨hx.1, hx.2.le.trans (by linarith [_root_.Real.pi_pos])⟩
        ⟨by linarith [_root_.Real.pi_pos], by linarith [_root_.Real.pi_pos]⟩ hx.2
    have hpos_Ioc : ∀ x ∈ Set.Ioc (π / 2) π, 0 < (-1 : ℝ) ^ m * eulerSpline (2 * m + 1) x :=
      fun x hx ↦ hhalf0 ▸ hmono ⟨by linarith [_root_.Real.pi_pos], by linarith [_root_.Real.pi_pos]⟩
        ⟨by linarith [_root_.Real.pi_pos, hx.1], hx.2⟩ hx.1
    have hderiv_even : ∀ x : ℝ, HasDerivAt (fun t ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) t)
        ((-1 : ℝ) ^ m * eulerSpline (2 * m + 1) x) x :=
      fun x ↦ (hasDerivAt_eulerSpline_succ (by omega : 1 ≤ 2 * m + 1) x).const_mul _
    have hcont_even : Continuous fun t ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) t :=
      (continuous_eulerSpline (by omega : 1 ≤ 2 * m + 2)).const_mul _
    have hanti_half1 : StrictAntiOn (fun t ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) t)
        (Set.Icc 0 (π / 2)) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 (π / 2)) hcont_even.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hderiv_even x).deriv]; exact hneg_Ico x ⟨hx.1.le, hx.2⟩
    have hmono_half2 : StrictMonoOn (fun t ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) t)
        (Set.Icc (π / 2) π) :=
      strictMonoOn_of_deriv_pos (convex_Icc (π / 2) π) hcont_even.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hderiv_even x).deriv]; exact hpos_Ioc x ⟨hx.1, hx.2.le⟩
    have h0_val : (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) 0 = 0 := by
      rw [eulerSpline_even_zero, mul_zero]
    have hpi_val : (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) π = 0 := by
      rw [show (π : ℝ) = 0 + π by ring, eulerSpline_add_pi, eulerSpline_even_zero, neg_zero,
        mul_zero]
    have hIoo_neg : ∀ x ∈ Set.Ioo (0 : ℝ) π, (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x < 0 := by
      intro x hx; rcases le_or_gt x (π / 2) with hxle | hxgt
      · exact h0_val ▸ hanti_half1 ⟨le_rfl, by linarith [_root_.Real.pi_pos]⟩ ⟨hx.1.le, hxle⟩ hx.1
      · exact hpi_val ▸ hmono_half2 ⟨hxgt.le, hx.2.le⟩ ⟨by linarith [_root_.Real.pi_pos], le_rfl⟩
          hx.2
    have hanti_neg_half : StrictAntiOn (fun t ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) t)
        (Set.Icc (-(π / 2)) (π / 2)) :=
      strictAntiOn_of_deriv_neg (convex_Icc (-(π / 2)) (π / 2)) hcont_even.continuousOn
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hderiv_even x).deriv]
          rcases le_or_gt 0 x with hx0 | hx0
          · exact hneg_Ico x ⟨hx0, hx.2⟩
          · rw [show (-1 : ℝ) ^ m * eulerSpline (2 * m + 1) x =
              -((-1 : ℝ) ^ m * eulerSpline (2 * m + 1) (x + π)) by rw [eulerSpline_add_pi]; ring,
              neg_lt_zero]
            exact hpos_Ioc (x + π) ⟨by linarith [hx.1], by linarith⟩
    have hmono_pi_half : StrictMonoOn (fun t ↦ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) t)
        (Set.Icc (π / 2) (3 * π / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc (π / 2) (3 * π / 2)) hcont_even.continuousOn
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hderiv_even x).deriv]
          rcases le_or_gt x π with hxpi | hxpi
          · exact hpos_Ioc x ⟨hx.1, hxpi⟩
          · have h := eulerSpline_add_pi (2 * m + 1) (x - π)
            rw [show x - π + π = x by ring] at h
            rw [show (-1 : ℝ) ^ m * eulerSpline (2 * m + 1) x =
              -((-1 : ℝ) ^ m * eulerSpline (2 * m + 1) (x - π)) by rw [h]; ring, neg_pos]
            exact hneg_Ico (x - π) ⟨by linarith, by linarith [hx.2]⟩
    have hbound : ∀ x ∈ Set.Icc (0 : ℝ) π,
        |eulerSpline (2 * m + 2) x| ≤ favardConst (2 * m + 2) := fun x hx ↦ by
      have hval_mid : (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) (π / 2) =
          -favardConst (2 * m + 2) := by
        rw [eulerSpline_even_pi_div_two, pow_succ (-1 : ℝ) m, ← mul_assoc, ← mul_assoc,
          ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
        ring
      have hmin : -favardConst (2 * m + 2) ≤ (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x := by
        rw [← hval_mid]; rcases le_or_gt x (π / 2) with hxle | hxgt
        · exact hanti_half1.antitoneOn ⟨hx.1, hxle⟩ ⟨by linarith [_root_.Real.pi_pos], le_rfl⟩ hxle
        · exact hmono_half2.monotoneOn ⟨le_rfl, by linarith [_root_.Real.pi_pos]⟩ ⟨hxgt.le, hx.2⟩
            hxgt.le
      have hmax : (-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x ≤ 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx0; · rw [h0_val]
        rcases eq_or_lt_of_le hx.2 with rfl | hxpi; · rw [hpi_val]
        exact (hIoo_neg x ⟨hx0, hxpi⟩).le
      have habs := abs_le.mpr ⟨hmin, hmax.trans (favardConst_pos _).le⟩
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
    exact ⟨hIoo_neg, hanti_neg_half, hmono_pi_half, hbound⟩
  induction m with
  | zero =>
    have hmono0 : StrictMonoOn (fun x ↦ (-1 : ℝ) ^ 0 * eulerSpline 1 x) (Set.Icc 0 π) :=
      fun a ha b hb hab ↦ by
        simp only [pow_zero, one_mul, eulerSpline_one_of_mem_Icc_zero_pi ha,
          eulerSpline_one_of_mem_Icc_zero_pi hb]; linarith
    have hb0 : ∀ x ∈ Set.Icc (0 : ℝ) π, |eulerSpline 1 x| ≤ favardConst 1 := fun x hx ↦ by
      rw [eulerSpline_one_of_mem_Icc_zero_pi hx, favardConst_one, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    exact ⟨⟨hmono0, hb0⟩, hodd_to_even 0 hmono0⟩
  | succ m ih =>
    have hderiv_odd : ∀ x : ℝ, HasDerivAt
        (fun t ↦ (-1 : ℝ) ^ (m + 1) * eulerSpline (2 * (m + 1) + 1) t)
        ((-1 : ℝ) ^ (m + 1) * eulerSpline (2 * m + 2) x) x :=
      fun x ↦ (hasDerivAt_eulerSpline_succ (by omega : 1 ≤ 2 * m + 2) x).const_mul _
    have hcont_odd : Continuous fun t ↦ (-1 : ℝ) ^ (m + 1) * eulerSpline (2 * (m + 1) + 1) t :=
      (continuous_eulerSpline (by omega : 1 ≤ 2 * (m + 1) + 1)).const_mul _
    have hmono_next : StrictMonoOn (fun x ↦ (-1 : ℝ) ^ (m + 1) * eulerSpline (2 * (m + 1) + 1) x)
        (Set.Icc 0 π) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 π) hcont_odd.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hderiv_odd x).deriv, pow_succ]
        nlinarith [ih.2.1 x hx, show (-1 : ℝ) ^ m * (-1) * eulerSpline (2 * m + 2) x =
          -((-1 : ℝ) ^ m * eulerSpline (2 * m + 2) x) by ring]
    have hbound_next : ∀ x ∈ Set.Icc (0 : ℝ) π,
        |eulerSpline (2 * (m + 1) + 1) x| ≤ favardConst (2 * (m + 1) + 1) := fun x hx ↦ by
      have hpi_val : (-1 : ℝ) ^ (m + 1) * eulerSpline (2 * (m + 1) + 1) π =
          favardConst (2 * (m + 1) + 1) := by
        rw [eulerSpline_odd_pi, ← mul_assoc, ← mul_pow,
          show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
      have h0_val : (-1 : ℝ) ^ (m + 1) * eulerSpline (2 * (m + 1) + 1) 0 =
          -favardConst (2 * (m + 1) + 1) := by
        have h0p := eulerSpline_add_pi (2 * (m + 1) + 1) 0
        rw [zero_add] at h0p; rw [h0p] at hpi_val; linarith
      have habs := abs_le.mpr
        ⟨h0_val ▸ hmono_next.monotoneOn ⟨le_rfl, _root_.Real.pi_nonneg⟩ hx hx.1,
         hpi_val ▸ hmono_next.monotoneOn hx ⟨_root_.Real.pi_nonneg, le_rfl⟩ hx.2⟩
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
    exact ⟨⟨hmono_next, hbound_next⟩, hodd_to_even (m + 1) hmono_next⟩

/-- Uniform bound: `|eulerSpline n x| ≤ favardConst n` for all `n : ℕ` and `x : ℝ`. -/
theorem abs_eulerSpline_le_favardConst (n : ℕ) (x : ℝ) : |eulerSpline n x| ≤ favardConst n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [favardConst_zero, eulerSpline_zero]; split_ifs <;> norm_num
  · set y : ℝ := x - (2 * π) * ↑⌊x / (2 * π)⌋
    have hy : y ∈ Set.Ico 0 (2 * π) := wrap_two_pi_mem_Ico x
    rw [periodic_wrap_eq (eulerSpline_periodic n) x]
    change |eulerSpline n y| ≤ favardConst n
    have hIcc : ∀ u ∈ Set.Icc (0 : ℝ) π, |eulerSpline n u| ≤ favardConst n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · exact (eulerSpline_lap_ind m).1.2
      · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]; exact (eulerSpline_lap_ind m).2.2.2.2
    rcases le_or_gt y π with hle | hgt
    · exact hIcc y ⟨hy.1, hle⟩
    · rw [show y = (y - π) + π by ring, eulerSpline_add_pi, abs_neg]
      exact hIcc (y - π) ⟨by linarith, by linarith [hy.2]⟩

private lemma eulerSpline_sign_shift (n m : ℕ) (k : ℤ) (u : ℝ) :
    (-1 : ℝ) ^ m * (-1 : ℝ) ^ k * eulerSpline n u =
      (-1 : ℝ) ^ m * eulerSpline n (u - (k : ℝ) * π) := by
  have h := eulerSpline_add_int_mul_pi n k (u - (k : ℝ) * π); rw [sub_add_cancel] at h
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_zpow, show (-1 : ℝ) * -1 = 1 by norm_num, one_zpow]
  calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ k * eulerSpline n u
      = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * eulerSpline n (u - (k : ℝ) * π) := by
        rw [h]; ring
    _ = (-1 : ℝ) ^ m * eulerSpline n (u - (k : ℝ) * π) := by rw [hsq]; ring

/-- Strict monotonicity of odd-order Euler splines on every half-period lap `[kπ, (k + 1)π]`. -/
theorem strictMonoOn_eulerSpline_odd_Icc (m : ℕ) (k : ℤ) :
    StrictMonoOn (fun x ↦ (-1 : ℝ) ^ m * (-1 : ℝ) ^ k * eulerSpline (2 * m + 1) x)
      (Set.Icc ((k : ℝ) * π) (((k : ℝ) + 1) * π)) := fun a ha b hb hab ↦ by
  simpa only [eulerSpline_sign_shift (2 * m + 1) m k] using (eulerSpline_lap_ind m).1.1
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

/-- Strict monotonicity of even-order Euler splines on every half-period lap
`[π / 2 + kπ, π / 2 + (k + 1)π]`. -/
theorem strictMonoOn_eulerSpline_even_Icc (m : ℕ) (k : ℤ) :
    StrictMonoOn (fun x ↦ (-1 : ℝ) ^ m * (-1 : ℝ) ^ k * eulerSpline (2 * m + 2) x)
      (Set.Icc (π / 2 + (k : ℝ) * π) (π / 2 + ((k : ℝ) + 1) * π)) := fun a ha b hb hab ↦ by
  simpa only [eulerSpline_sign_shift (2 * m + 2) m k] using (eulerSpline_lap_ind m).2.2.2.1
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

end PaperLib.Real
