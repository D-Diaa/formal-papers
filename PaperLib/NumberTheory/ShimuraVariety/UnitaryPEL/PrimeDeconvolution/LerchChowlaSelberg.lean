/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula.ChowlaSelbergPeriod
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.QuadraticLogDeriv
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues

/-!
# Analytic Lerch–Chowla–Selberg Identity and Functional Equation for Imaginary Quadratic L-Functions

Establishes unconditionally (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
the analytic Lerch formula for `HurwitzZeta.hurwitzZeta` at `s = 0`, the completed and uncompleted
functional equations and non-vanishing at `s = 0, 1` for primitive imaginary quadratic Dirichlet
`L`-functions `L(s, χ_{-D})`, the `s = 0 ↔ s = 1` logarithmic-derivative reflection identity, the
Lerch–Chowla–Selberg Gamma formula with zero raw matching-hypothesis binders, rational `a / D`
digamma evaluations, closed `D = 3, 4, 7` evaluations, and drop-one sharpness probes (`D = 5` even
parity; level-`12` imprimitive lift).

## References

* M. Lerch, Bull. Sci. Math. (2) **21** (1897), 290–304.
* S. Chowla and A. Selberg, J. Reine Angew. Math. **227** (1967), 86–110.
* P. Colmez, Ann. of Math. (2) **138** (1993), no. 3, 625–683.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, Astérisque **421** (2020).
-/

public noncomputable section

open Complex Filter Finset Metric Set Topology
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.QuadraticLogDeriv
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.PrimeDeconvolution.LerchChowlaSelberg

/-! ### Section 1: Unconditional Lerch Formula for `HurwitzZeta.hurwitzZeta` at `s = 0` -/

section UnconditionalLerchFormula

/-- The `n`-th term of the Weierstrass logarithmic Gamma difference series
`log (n + 1) - log (n + x) + (x - 1) / (n + 1)` at `x > 0`. -/
@[expose] def lerchWeierstrassTerm (x : ℝ) (n : ℕ) : ℝ :=
  Real.log ((n + 1 : ℕ) : ℝ) - Real.log ((n : ℝ) + x) + (x - 1) / ((n + 1 : ℕ) : ℝ)

/-- The `n`-th term of the regularized Hurwitz–Riemann difference series
`(n + x)^(-s) - (n + 1)^(-s) + s (x - 1) (n + 1)^(-(s + 1))`. -/
@[expose] def hurwitzRegTerm (x : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  (((n : ℝ) + x : ℝ) : ℂ) ^ (-s) - (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) +
    s * ((x - 1 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + 1))

private lemma sum_range_log_succ (N : ℕ) :
    ∑ m ∈ Finset.range N, Real.log ((m + 1 : ℕ) : ℝ) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]; ring

private lemma partial_sum_lerchWeierstrassTerm (x : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, lerchWeierstrassTerm x m =
      Real.BohrMollerup.logGammaSeq x N + (Real.log (x + (N : ℝ)) - Real.log (N : ℝ)) +
        (x - 1) * ((harmonic N : ℝ) - Real.log (N : ℝ)) := by
  have hharm : ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ)⁻¹ = (harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  have hsplit : ∑ m ∈ Finset.range N, lerchWeierstrassTerm x m =
      (∑ m ∈ Finset.range N, Real.log ((m + 1 : ℕ) : ℝ)) -
        (∑ m ∈ Finset.range N, Real.log (x + (m : ℝ))) +
        (x - 1) * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ)⁻¹ := by
    simp only [lerchWeierstrassTerm, div_eq_mul_inv, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
  rw [hsplit, sum_range_log_succ, hharm, Real.BohrMollerup.logGammaSeq, Finset.sum_range_succ]; ring

private lemma summable_lerchWeierstrassTerm {x : ℝ} (hx : 0 < x) :
    Summable (lerchWeierstrassTerm x) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr h1
  set C : ℝ := 2 * (x - 1) ^ 2
  have hN0 : ∀ n : ℕ, 2 * |x - 1| ≤ ((n + 1 : ℕ) : ℝ) →
      |lerchWeierstrassTerm x n| ≤ C / ((n + 1 : ℕ) : ℝ) ^ 2 := fun n hn ↦ by
    set a : ℝ := ((n + 1 : ℕ) : ℝ); have ha_pos : 0 < a := by positivity
    set u : ℝ := (x - 1) / a
    have hu_abs : |u| ≤ 1 / 2 := by rw [abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]; linarith
    have h1pu : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu_abs).1]
    have hnx_pos : 0 < (n : ℝ) + x := by positivity
    have hdiv_eq : ((n : ℝ) + x) / a = 1 + u := by
      dsimp only [a, u]; push_cast; field_simp [ha_pos.ne']; ring
    have hterm_eq : lerchWeierstrassTerm x n = u - Real.log (1 + u) := by
      rw [lerchWeierstrassTerm, ← hdiv_eq, Real.log_div hnx_pos.ne' ha_pos.ne']
      dsimp only [u]; ring
    have hup : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    have hlow : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
      rw [Real.log_inv] at hinv
      have hdiff : u - (1 - (1 + u)⁻¹) = u ^ 2 / (1 + u) := by
        field_simp [(by linarith : 1 + u ≠ 0)]; ring
      have hfrac : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 + u)]; nlinarith [sq_nonneg u]
      linarith
    rw [hterm_eq, abs_of_nonneg (by linarith)]
    calc u - Real.log (1 + u) ≤ 2 * u ^ 2 := by linarith
      _ = C / a ^ 2 := by dsimp only [C, u]; field_simp [ha_pos.ne']
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x - 1|)
  rw [← summable_nat_add_iff N]
  refine ((summable_nat_add_iff N).mpr (hbase.mul_left C)).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs]
  have hk : 2 * |x - 1| ≤ ((k + N + 1 : ℕ) : ℝ) := by
    have hle : (N : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + N + 1)
    linarith
  simpa only [one_div, div_eq_mul_inv, one_mul] using hN0 (k + N) hk

/-- **Weierstrass Logarithmic Gamma Series Evaluation**: for every real `x > 0`,
`∑_{n = 0}^∞ (log (n + 1) - log (n + x) + (x - 1) / (n + 1)) = log Γ(x) + γ (x - 1)`. -/
theorem hasSum_lerchWeierstrassTerm {x : ℝ} (hx : 0 < x) :
    HasSum (lerchWeierstrassTerm x)
      (Real.log (Real.Gamma x) + Real.eulerMascheroniConstant * (x - 1)) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_lerchWeierstrassTerm hx).norm]
  have hlogG : Tendsto (Real.BohrMollerup.logGammaSeq x) atTop (𝓝 (Real.log (Real.Gamma x))) := by
    have hfeq : ∀ {y : ℝ}, 0 < y → (Real.log ∘ Real.Gamma) (y + 1) =
        (Real.log ∘ Real.Gamma) y + Real.log y := fun {y} hy ↦ by
      simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
        Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']; ring
    simpa [Real.Gamma_one, Real.log_one, sub_zero] using
      Real.BohrMollerup.tendsto_logGammaSeq Real.convexOn_log_Gamma hfeq hx
  have hlog_shift :
      Tendsto (fun N : ℕ ↦ Real.log (x + (N : ℝ)) - Real.log (N : ℝ)) atTop (𝓝 0) :=
    ((Real.tendsto_log_comp_add_sub_log x).comp tendsto_natCast_atTop_atTop).congr fun _ ↦ by
      simp [add_comm]
  have htot := (hlogG.add hlog_shift).add (Real.tendsto_harmonic_sub_log.const_mul (x - 1))
  rw [add_zero, mul_comm (x - 1)] at htot
  exact htot.congr fun N ↦ (partial_sum_lerchWeierstrassTerm x N).symm

private lemma hasDerivAt_one_add_mul_cpow {u t : ℝ} {c : ℂ} (hpos : 0 < 1 + t * u) :
    HasDerivAt (fun y : ℝ ↦ ((1 + y * u : ℝ) : ℂ) ^ c)
      (c * (u : ℂ) * ((1 + t * u : ℝ) : ℂ) ^ (c - 1)) t := by
  have hlinC : HasDerivAt (fun z : ℂ ↦ 1 + z * (u : ℂ)) (u : ℂ) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const (u : ℂ)).const_add 1
  have hmem : (1 + (t : ℂ) * (u : ℂ)) ∈ slitPlane := by
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add] using
      Complex.ofReal_mem_slitPlane.mpr hpos
  refine ((hlinC.cpow_const (c := c) hmem).comp_ofReal.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by push_cast; rfl)).congr_deriv (by push_cast; ring)

private lemma norm_hurwitzRegTerm_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs_re : -(1 / 4 : ℝ) < s.re) (hs_norm : ‖s‖ ≤ R) :
    ‖hurwitzRegTerm x n s‖ ≤
      R * (R + 1) * (2 : ℝ) ^ (R + 2) * ((n + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have ha2 : (2 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast (by omega : 2 ≤ n + 1)
  set u : ℝ := (x - 1) / a
  have hu_le : |u| ≤ 1 / a := by
    rw [abs_div, abs_of_pos ha_pos]
    exact div_le_div_of_nonneg_right (by rw [abs_of_nonpos (by linarith)]; linarith) ha_pos.le
  have hu_half : |u| ≤ 1 / 2 := hu_le.trans (one_div_le_one_div_of_le (by norm_num) ha2)
  have h1tu : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ 1 + t * u ∧ 1 + t * u ≤ 1 := fun t ht ↦ by
    have htu_nonpos : t * u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht.1 (div_nonpos_of_nonpos_of_nonneg (by linarith) ha_pos.le)
    have h1 : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu_half).1
    exact ⟨by nlinarith [ht.1, ht.2], by linarith⟩
  have h1u_pos : 0 < 1 + u := by linarith [(h1tu 1 ⟨zero_le_one, le_rfl⟩).1]
  have hnx_eq : ((n : ℝ) + x : ℝ) = a * (1 + u) := by
    dsimp only [a, u]; push_cast; field_simp [ha_pos.ne']; ring
  have hfac : hurwitzRegTerm x n s =
      (a : ℂ) ^ (-s) * (((1 + u : ℝ) : ℂ) ^ (-s) - 1 + s * (u : ℂ)) := by
    change (((n : ℝ) + x : ℝ) : ℂ) ^ (-s) - (a : ℂ) ^ (-s) +
        s * ((x - 1 : ℝ) : ℂ) * (a : ℂ) ^ (-(s + 1)) = _
    rw [hnx_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha_pos.le h1u_pos.le,
      show -(s + 1) = -s + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha_pos.ne'), Complex.cpow_neg_one,
      show (u : ℂ) = ((x - 1 : ℝ) : ℂ) * (a : ℂ)⁻¹ by
        dsimp only [u]; rw [div_eq_mul_inv]; push_cast; rfl]
    ring
  set M1 : ℝ := (R + 1) * |u| * (2 : ℝ) ^ (R + 2)
  set h : ℝ → ℂ := fun t ↦ ((1 + t * u : ℝ) : ℂ) ^ (-s - 1)
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h ((-s - 1) * (u : ℂ) * ((1 + t * u : ℝ) : ℂ) ^ (-s - 2)) t := fun t ht ↦ by
    simpa only [show (-s - 1 : ℂ) - 1 = -s - 2 by ring] using
      hasDerivAt_one_add_mul_cpow (c := -s - 1) (by linarith [(h1tu t ht).1])
  have hh_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv h t‖ ≤ M1 := fun t ht ↦ by
    have hpos : 0 < 1 + t * u := by linarith [(h1tu t ht).1]
    rw [(hh_deriv t ht).deriv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, show (-s - 2).re = -(s.re + 2) by simp; ring,
      Real.rpow_neg hpos.le]
    have hpow_le : ((1 + t * u) ^ (s.re + 2))⁻¹ ≤ (2 : ℝ) ^ (R + 2) := by
      have h2 := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) (h1tu t ht).1 (by linarith : 0 ≤ s.re + 2))
      have h3 : ((1 / 2 : ℝ) ^ (s.re + 2))⁻¹ = (2 : ℝ) ^ (s.re + 2) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
      exact h2.trans (h3 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [(Complex.re_le_norm s).trans hs_norm]))
    have hsn1 : ‖-s - 1‖ ≤ R + 1 :=
      (norm_sub_le (-s) 1).trans (by rw [norm_neg, norm_one]; linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hsn1 (abs_nonneg _)) hpow_le
      (by positivity) (by positivity)
  have hh_mvt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h t - 1‖ ≤ M1 := fun t ht ↦ by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun y hy ↦ (hh_deriv y hy).differentiableAt) hh_bound
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    rw [show h 0 = 1 by simp [h], sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) ht.2)
  set g : ℝ → ℂ := fun t ↦ ((1 + t * u : ℝ) : ℂ) ^ (-s) - 1 + s * ((t * u : ℝ) : ℂ)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((-s) * (u : ℂ) * (h t - 1)) t :=
    fun t ht ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ s * ((y * u : ℝ) : ℂ)) (s * (u : ℂ)) t :=
        ((by simpa using (hasDerivAt_id t).mul_const u : HasDerivAt (fun y : ℝ ↦ y * u) u t)
          |>.ofReal_comp).const_mul s
      have hcp := hasDerivAt_one_add_mul_cpow (u := u) (t := t) (c := -s)
        (by linarith [(h1tu t ht).1])
      refine ((hcp.sub_const 1).add hlin).congr_deriv ?_
      dsimp only [h]; ring
  have hg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ R * |u| * M1 := fun t ht ↦ by
    rw [(hg_deriv t ht).deriv, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hs_norm (abs_nonneg _)) (hh_mvt t ht)
      (norm_nonneg _) (by positivity)
  have hg1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun y hy ↦ (hg_deriv y hy).differentiableAt) hg_bound
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [show g 0 = 0 by simp [g], show g 1 = ((1 + u : ℝ) : ℂ) ^ (-s) - 1 + s * (u : ℂ) by simp [g],
    sub_zero, sub_zero, norm_one, mul_one] at hg1
  have hnorm_a : ‖(a : ℂ) ^ (-s)‖ ≤ a ^ (1 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha_pos, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hu2 : |u| ^ 2 ≤ a ^ (-(2 : ℝ)) :=
    (pow_le_pow_left₀ (abs_nonneg _) hu_le 2).trans_eq
      (by rw [one_div, inv_pow, Real.rpow_neg ha_pos.le, Real.rpow_two])
  rw [hfac, norm_mul]
  calc ‖(a : ℂ) ^ (-s)‖ * ‖((1 + u : ℝ) : ℂ) ^ (-s) - 1 + s * (u : ℂ)‖
      ≤ a ^ (1 / 4 : ℝ) * (R * |u| * M1) := mul_le_mul hnorm_a hg1 (norm_nonneg _) (by positivity)
    _ = R * (R + 1) * (2 : ℝ) ^ (R + 2) * (a ^ (1 / 4 : ℝ) * |u| ^ 2) := by dsimp only [M1]; ring
    _ ≤ R * (R + 1) * (2 : ℝ) ^ (R + 2) * (a ^ (1 / 4 : ℝ) * a ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu2 (by positivity)) (by positivity)
    _ = R * (R + 1) * (2 : ℝ) ^ (R + 2) * a ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num

private lemma differentiable_hurwitzRegTerm {x : ℝ} (hx0 : 0 < x) (n : ℕ) :
    Differentiable ℂ (fun s ↦ hurwitzRegTerm x n s) := by
  have hnx : (((n : ℝ) + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn1 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (((n : ℝ) + x : ℝ) : ℂ) ^ (-s)) :=
    fun _ ↦ differentiableAt_id.neg.const_cpow (.inl hnx)
  have h2 : Differentiable ℂ (fun s : ℂ ↦ (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) :=
    fun _ ↦ differentiableAt_id.neg.const_cpow (.inl hn1)
  have h3 : Differentiable ℂ (fun s : ℂ ↦ (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + 1))) :=
    fun _ ↦ (differentiableAt_id.add_const 1).neg.const_cpow (.inl hn1)
  exact (h1.sub h2).add ((differentiable_id.mul_const _).mul h3)

private lemma differentiableOn_tsum_hurwitzRegTerm {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {R : ℝ}
    (hR : 1 ≤ R) :
    let Ω : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re} ∩ ball 0 R
    DifferentiableOn ℂ (fun s ↦ ∑' n : ℕ, hurwitzRegTerm x n s) Ω ∧
      TendstoLocallyUniformlyOn (fun N s ↦ ∑ n ∈ Finset.range N, hurwitzRegTerm x n s)
        (fun s ↦ ∑' n : ℕ, hurwitzRegTerm x n s) atTop Ω := by
  intro Ω
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  set C : ℝ := R * (R + 1) * (2 : ℝ) ^ (R + 2)
  let M : ℕ → ℝ := fun n ↦
    if n = 0 then x ^ (-R) + 1 + R * |x - 1| else C * ((n + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))
  have hM_sum : Summable M := by
    have h74 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(7 / 4 : ℝ))) := by
      have h0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 4 : ℝ))) := by
        simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
        exact Real.summable_nat_rpow_inv.mpr (by norm_num)
      exact (summable_nat_add_iff 1).mpr h0
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr (h74.mul_left C)).congr fun k ↦ by simp [M]
  have hbound : ∀ (n : ℕ) (s : ℂ), s ∈ Ω → ‖hurwitzRegTerm x n s‖ ≤ M n := fun n s hs ↦ by
    have hs_norm : ‖s‖ ≤ R := (mem_ball_zero_iff.mp hs.2).le
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [M, ↓reduceIte, hurwitzRegTerm, Nat.cast_zero, zero_add, Nat.cast_one,
        Complex.ofReal_one, Complex.one_cpow, mul_one]
      have hxs : ‖(x : ℂ) ^ (-s)‖ ≤ x ^ (-R) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
        exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith [Complex.re_le_norm s])
      have hlin : ‖s * ((x - 1 : ℝ) : ℂ)‖ ≤ R * |x - 1| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hs_norm (abs_nonneg _)
      calc ‖(x : ℂ) ^ (-s) - 1 + s * ((x - 1 : ℝ) : ℂ)‖
          ≤ ‖(x : ℂ) ^ (-s) - 1‖ + ‖s * ((x - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖(x : ℂ) ^ (-s)‖ + ‖(1 : ℂ)‖) + ‖s * ((x - 1 : ℝ) : ℂ)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ x ^ (-R) + 1 + R * |x - 1| := by rw [norm_one]; linarith
    · simp only [M, hn0, ↓reduceIte]
      exact norm_hurwitzRegTerm_le hx0 hx1 hR (Nat.pos_of_ne_zero hn0) hs.1 hs_norm
  have hloc := (tendstoUniformlyOn_tsum_nat hM_sum hbound).tendstoLocallyUniformlyOn
  have hdiff_fin : ∀ᶠ N in (atTop : Filter ℕ),
      DifferentiableOn ℂ (fun s ↦ ∑ n ∈ Finset.range N, hurwitzRegTerm x n s) Ω :=
    Eventually.of_forall fun N ↦
      (Differentiable.fun_sum fun n _ ↦ differentiable_hurwitzRegTerm hx0 n).differentiableOn
  exact ⟨hloc.differentiableOn hdiff_fin hΩ_open, hloc⟩

private lemma summable_one_div_nat_add_one_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ z) := by
  have hreal : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ z.re)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hz)
  refine Summable.of_norm (hreal.congr fun n ↦ ?_)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [one_div, norm_inv, show (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos]

private lemma isPreconnected_halfSpace_ball_sdiff_one {R : ℝ} (hR : 3 ≤ R) :
    IsPreconnected (({z : ℂ | -(1 / 4 : ℝ) < z.re} ∩ ball 0 R) \ {1}) := by
  set Ω : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re} ∩ ball 0 R
  set U : Set ℂ := Ω \ {1}
  have hΩ_conv : Convex ℝ Ω := (convex_halfSpace_re_gt (-(1 / 4 : ℝ))).inter (convex_ball 0 R)
  set w : ℂ := (2 : ℂ) + (1 / 2 : ℂ) * Complex.I
  have hw_mem : w ∈ U := by
    refine ⟨⟨by simp [w]; norm_num, mem_ball_zero_iff.mpr ?_⟩, fun h ↦ ?_⟩
    · have hle : ‖w‖ ≤ ‖(2 : ℂ)‖ + ‖(1 / 2 : ℂ) * Complex.I‖ := norm_add_le _ _
      simp only [Complex.norm_ofNat, norm_mul, Complex.norm_div, norm_one,
        Complex.norm_I, mul_one] at hle
      linarith
    · have him := congrArg Complex.im h; simp [w] at him
  have h2_mem : (2 : ℂ) ∈ U :=
    ⟨⟨by norm_num, mem_ball_zero_iff.mpr (by simp; linarith)⟩, by norm_num⟩
  have hjoin_ge : ∀ z ∈ U, 0 ≤ z.im → JoinedIn U z w := fun z hz hzim ↦
    JoinedIn.of_segment_subset fun p hp ↦ ⟨hΩ_conv.segment_subset hz.1 hw_mem.1 hp, by
      rcases hp with ⟨a, b, ha, hb, hab, rfl⟩; intro h1
      have him := congrArg Complex.im h1; simp [w, Complex.real_smul] at him
      have hb0 : b = 0 := by nlinarith
      subst hb0; have ha1 : a = 1 := by linarith
      subst ha1; simp only [one_smul, zero_smul, add_zero] at h1; exact hz.2 h1⟩
  have hjoin_lt : ∀ z ∈ U, z.im < 0 → JoinedIn U z (2 : ℂ) := fun z hz hzim ↦
    JoinedIn.of_segment_subset fun p hp ↦ ⟨hΩ_conv.segment_subset hz.1 h2_mem.1 hp, by
      rcases hp with ⟨a, b, ha, hb, hab, rfl⟩; intro h1
      have him := congrArg Complex.im h1; simp [Complex.real_smul] at him
      have ha0 : a = 0 := him.resolve_right hzim.ne
      subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_smul, one_smul, zero_add] at h1; norm_num at h1⟩
  have hpc : IsPathConnected U := ⟨w, hw_mem, fun z hz ↦ by
    by_cases him : 0 ≤ z.im
    · exact (hjoin_ge z hz him).symm
    · exact (hjoin_ge 2 h2_mem (by simp)).symm.trans (hjoin_lt z hz (not_le.mp him)).symm⟩
  exact (IsPathConnected.isConnected hpc).isPreconnected

/-- **Regularized Hurwitz–Riemann Analytic Identity on `Re s > -1/4`**: for `0 < x ≤ 1` and
`s ≠ 1` with `-1/4 < Re s`,
`ζ(s, x) - ζ(s) = (∑' n, hurwitzRegTerm x n s) - (x - 1) * riemannZeta₁ (s + 1)`. -/
theorem hurwitzZeta_sub_riemannZeta_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {s : ℂ}
    (hs : -(1 / 4 : ℝ) < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s - riemannZeta s =
      (∑' n : ℕ, hurwitzRegTerm x n s) - ((x - 1 : ℝ) : ℂ) * riemannZeta₁ (s + 1) := by
  set R : ℝ := max 3 (‖s‖ + 1)
  have hR3 : 3 ≤ R := le_max_left 3 (‖s‖ + 1)
  set Ω : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re} ∩ ball 0 R
  have hΩ_open : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  set U : Set ℂ := Ω \ {1}
  have hU_open : IsOpen U := hΩ_open.sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := isPreconnected_halfSpace_ball_sdiff_one hR3
  have h2_mem : (2 : ℂ) ∈ U :=
    ⟨⟨by norm_num, mem_ball_zero_iff.mpr (by simp; linarith)⟩, by norm_num⟩
  have hs_mem : s ∈ U :=
    ⟨⟨hs, mem_ball_zero_iff.mpr (lt_of_lt_of_le (by linarith) (le_max_right 3 (‖s‖ + 1)))⟩, hs1⟩
  have hLHS_an : AnalyticOnNhd ℂ
      (fun z ↦ HurwitzZeta.hurwitzZeta (x : UnitAddCircle) z - riemannZeta z) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ ((HurwitzZeta.differentiableAt_hurwitzZeta _ hz.2).sub
        (differentiableAt_riemannZeta hz.2)).differentiableWithinAt) hU_open
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z ↦ (∑' n : ℕ, hurwitzRegTerm x n z) - ((x - 1 : ℝ) : ℂ) * riemannZeta₁ (z + 1)) U := by
    have hF := (differentiableOn_tsum_hurwitzRegTerm hx0 hx1 (by linarith : 1 ≤ R)).1
    have hZ : Differentiable ℂ (fun z : ℂ ↦ ((x - 1 : ℝ) : ℂ) * riemannZeta₁ (z + 1)) :=
      (differentiable_riemannZeta₁.comp (differentiable_id.add_const 1)).const_mul _
    exact ((hF.mono Set.sdiff_subset).sub hZ.differentiableOn).analyticOnNhd hU_open
  have hev : (fun z ↦ HurwitzZeta.hurwitzZeta (x : UnitAddCircle) z - riemannZeta z) =ᶠ[𝓝 (2 : ℂ)]
      fun z ↦ (∑' n : ℕ, hurwitzRegTerm x n z) - ((x - 1 : ℝ) : ℂ) * riemannZeta₁ (z + 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : 1 < (2 : ℂ).re)] with z hz
    have hsum1 : HasSum (fun n : ℕ ↦ (((n : ℝ) + x : ℝ) : ℂ) ^ (-z))
        (HurwitzZeta.hurwitzZeta (x : UnitAddCircle) z) :=
      (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx0.le, hx1⟩ hz).congr_fun fun _ ↦ by
        rw [one_div, ← Complex.cpow_neg]; simp
    have hsum2 : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-z)) (riemannZeta z) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
      exact (summable_one_div_nat_add_one_cpow hz).hasSum.congr_fun fun _ ↦ by
        rw [one_div, ← Complex.cpow_neg]; push_cast; rfl
    have hsum3 : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(z + 1)))
        (riemannZeta (z + 1)) := by
      have hz1 : 1 < (z + 1).re := by simp; linarith
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz1]
      exact (summable_one_div_nat_add_one_cpow hz1).hasSum.congr_fun fun _ ↦ by
        rw [one_div, ← Complex.cpow_neg]; push_cast; rfl
    have htsum_eq : ∑' n : ℕ, hurwitzRegTerm x n z = HurwitzZeta.hurwitzZeta (x : UnitAddCircle) z -
        riemannZeta z + z * ((x - 1 : ℝ) : ℂ) * riemannZeta (z + 1) := by
      rw [← ((hsum1.sub hsum2).add (hsum3.mul_left (z * ((x - 1 : ℝ) : ℂ)))).tsum_eq]
      exact tsum_congr fun _ ↦ by simp [hurwitzRegTerm, mul_assoc]
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; linarith
    have hmul_z : z * riemannZeta (z + 1) = riemannZeta₁ (z + 1) := by
      rw [riemannZeta_eq_inv_sub_mul (by simp [hz0]), add_sub_cancel_right, ← mul_assoc,
        mul_inv_cancel₀ hz0, one_mul]
    rw [htsum_eq, show z * ((x - 1 : ℝ) : ℂ) * riemannZeta (z + 1) =
      ((x - 1 : ℝ) : ℂ) * (z * riemannZeta (z + 1)) by ring, hmul_z]; ring
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_conn h2_mem hev hs_mem

/-- **Unconditional Hurwitz Zeta Value at `s = 0`**: for `0 < x ≤ 1`, `ζ(0, x) = 1 / 2 - x`. -/
theorem hurwitzZeta_zero_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) 0 = ((1 / 2 - x : ℝ) : ℂ) := by
  have heq := hurwitzZeta_sub_riemannZeta_eq hx0 hx1 (s := 0) (by norm_num) zero_ne_one
  have hsum0 : ∑' n : ℕ, hurwitzRegTerm x n 0 = 0 := by simp [hurwitzRegTerm]
  rw [hsum0, zero_sub, zero_add, riemannZeta_zero, riemannZeta₁_one, mul_one] at heq
  push_cast at heq ⊢; linear_combination heq

/-- **Unconditional Analytic Lerch Formula at `s = 0`**: for every `0 < x ≤ 1`,
`deriv (HurwitzZeta.hurwitzZeta x) 0 = log Γ(x) - (1 / 2) log (2π)`. -/
theorem deriv_hurwitzZeta_zero_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    deriv (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma x) - (1 / 2 : ℝ) * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
  set Ω : Set ℂ := {z : ℂ | -(1 / 4 : ℝ) < z.re} ∩ ball 0 2
  have hΩ_open : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have h0_mem : (0 : ℂ) ∈ Ω := ⟨by norm_num, mem_ball_self (by norm_num)⟩
  obtain ⟨hF_diff, hF_loc⟩ := differentiableOn_tsum_hurwitzRegTerm hx0 hx1 (R := 2) (by norm_num)
  have hterm_deriv : ∀ n : ℕ,
      HasDerivAt (fun s ↦ hurwitzRegTerm x n s) (lerchWeierstrassTerm x n : ℂ) 0 := fun n ↦ by
    have hnx_pos : 0 < (n : ℝ) + x := by positivity
    have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : HasDerivAt (fun s : ℂ ↦ (((n : ℝ) + x : ℝ) : ℂ) ^ (-s))
        (-Complex.log (((n : ℝ) + x : ℝ) : ℂ)) 0 := by
      simpa [neg_zero, Complex.cpow_zero] using
        HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)).neg
          (.inl (Complex.ofReal_ne_zero.mpr hnx_pos.ne'))
    have h2 : HasDerivAt (fun s : ℂ ↦ (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s))
        (-Complex.log (((n + 1 : ℕ) : ℝ) : ℂ)) 0 := by
      simpa [neg_zero, Complex.cpow_zero] using
        HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)).neg
          (.inl (Complex.ofReal_ne_zero.mpr hn1_pos.ne'))
    have h3 : HasDerivAt
        (fun s : ℂ ↦ s * ((x - 1 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + 1)))
        (((x - 1 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) 0 := by
      have ha : HasDerivAt (fun s : ℂ ↦ s * ((x - 1 : ℝ) : ℂ)) ((x - 1 : ℝ) : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((x - 1 : ℝ) : ℂ)
      have hb : DifferentiableAt ℂ (fun s : ℂ ↦ (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + 1))) 0 :=
        ((differentiableAt_id.add_const 1).neg).const_cpow
          (.inl (Complex.ofReal_ne_zero.mpr hn1_pos.ne'))
      have hmul : HasDerivAt
          (fun s : ℂ ↦ s * ((x - 1 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + 1)))
          (((x - 1 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-((0 : ℂ) + 1)) +
            0 * ((x - 1 : ℝ) : ℂ) *
              deriv (fun s : ℂ ↦ (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + 1))) 0) 0 :=
        ha.mul hb.hasDerivAt
      simpa only [zero_add, Complex.cpow_neg_one, zero_mul, add_zero] using hmul
    refine ((h1.sub h2).add h3).congr_deriv ?_
    rw [lerchWeierstrassTerm, div_eq_mul_inv]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_log hn1_pos.le, Complex.ofReal_log hnx_pos.le]
    ring
  have hdiff_fin : ∀ᶠ N in (atTop : Filter ℕ),
      DifferentiableOn ℂ (fun s ↦ ∑ n ∈ Finset.range N, hurwitzRegTerm x n s) Ω :=
    Eventually.of_forall fun N ↦
      (Differentiable.fun_sum fun n _ ↦ differentiable_hurwitzRegTerm hx0 n).differentiableOn
  have hF_deriv_tendsto := (hF_loc.deriv hdiff_fin hΩ_open).tendsto_at h0_mem
  have hfin_deriv : ∀ N : ℕ,
      deriv (fun s ↦ ∑ n ∈ Finset.range N, hurwitzRegTerm x n s) 0 =
        ∑ n ∈ Finset.range N, (lerchWeierstrassTerm x n : ℂ) := fun N ↦
    (HasDerivAt.fun_sum fun n _ ↦ hterm_deriv n).deriv
  have hsum_C : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (lerchWeierstrassTerm x n : ℂ)) atTop
      (𝓝 (((Real.log (Real.Gamma x) + Real.eulerMascheroniConstant * (x - 1) : ℝ) : ℂ))) := by
    have hR_t := (hasSum_iff_tendsto_nat_of_summable_norm
      (summable_lerchWeierstrassTerm hx0).norm).mp (hasSum_lerchWeierstrassTerm hx0)
    exact ((Complex.continuous_ofReal.tendsto _).comp hR_t).congr fun N ↦ by
      simp [Complex.ofReal_sum]
  have hF_deriv0 : deriv (fun s ↦ ∑' n : ℕ, hurwitzRegTerm x n s) 0 =
      ((Real.log (Real.Gamma x) + Real.eulerMascheroniConstant * (x - 1) : ℝ) : ℂ) :=
    tendsto_nhds_unique (hF_deriv_tendsto.congr hfin_deriv) hsum_C
  have hev : (fun z ↦ HurwitzZeta.hurwitzZeta (x : UnitAddCircle) z - riemannZeta z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (∑' n : ℕ, hurwitzRegTerm x n z) - ((x - 1 : ℝ) : ℂ) * riemannZeta₁ (z + 1) := by
    filter_upwards [(hΩ_open.sdiff isClosed_singleton).mem_nhds ⟨h0_mem, zero_ne_one⟩] with z hz
    exact hurwitzZeta_sub_riemannZeta_eq hx0 hx1 hz.1.1 hz.2
  have hderiv_eq := hev.deriv_eq
  have hLHS : deriv (fun z ↦ HurwitzZeta.hurwitzZeta (x : UnitAddCircle) z - riemannZeta z) 0 =
      deriv (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) 0 - deriv riemannZeta 0 :=
    deriv_fun_sub (HurwitzZeta.differentiableAt_hurwitzZeta _ zero_ne_one)
      (differentiableAt_riemannZeta zero_ne_one)
  have hZ1_deriv : HasDerivAt (fun z : ℂ ↦ ((x - 1 : ℝ) : ℂ) * riemannZeta₁ (z + 1))
      (((x - 1 : ℝ) : ℂ) * (Real.eulerMascheroniConstant : ℂ)) 0 := by
    have hc : HasDerivAt (fun z : ℂ ↦ riemannZeta₁ (z + 1)) (deriv riemannZeta₁ 1) 0 := by
      have h1 := HasDerivAt.comp (0 : ℂ) (h₂ := riemannZeta₁) (h := fun z : ℂ ↦ z + 1)
        (differentiable_riemannZeta₁ (0 + 1)).hasDerivAt ((hasDerivAt_id' (0 : ℂ)).add_const 1)
      simpa only [Function.comp_def, zero_add, mul_one] using h1
    simpa [deriv_riemannZeta₁_one] using hc.const_mul ((x - 1 : ℝ) : ℂ)
  have hRHS : deriv (fun z ↦ (∑' n : ℕ, hurwitzRegTerm x n z) -
        ((x - 1 : ℝ) : ℂ) * riemannZeta₁ (z + 1)) 0 =
      deriv (fun s ↦ ∑' n : ℕ, hurwitzRegTerm x n s) 0 -
        ((x - 1 : ℝ) : ℂ) * (Real.eulerMascheroniConstant : ℂ) := by
    rw [deriv_fun_sub (hF_diff.differentiableAt (hΩ_open.mem_nhds h0_mem))
      hZ1_deriv.differentiableAt, hZ1_deriv.deriv]
  have hlog2π : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity)]
  rw [hLHS, hRHS, hF_deriv0, deriv_riemannZeta_zero, hlog2π] at hderiv_eq
  push_cast at hderiv_eq ⊢
  linear_combination hderiv_eq

end UnconditionalLerchFormula

/-! ### Section 2: Functional Equation, Non-Vanishing, and `s = 0 ↔ s = 1` Log-Deriv Identity -/

section FunctionalEquationAndLogDeriv

/-- Every negative fundamental discriminant `-D < 0` satisfies `3 ≤ D`. -/
theorem three_le_of_isFundamentalDiscr_neg {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    3 ≤ D := by
  have hne : D ≠ 0 := (_root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD).ne
  by_contra hlt
  have hcases : D = 1 ∨ D = 2 := by omega
  rcases hcases with rfl | rfl
  · exact not_isFundamentalDiscr_neg_one hD
  · have hm := hD.emod_four_eq_zero_or_one; omega

private lemma quadChar_inv_eq_self (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    (_root_.UnitaryShimura.quadChar D hD)⁻¹ = _root_.UnitaryShimura.quadChar D hD :=
  inv_eq_iff_mul_eq_one.mpr
    (by rw [← sq]; exact (_root_.UnitaryShimura.quadChar_isQuadratic D hD).sq_eq_one)

/-- **Completed Functional Equation for Imaginary Quadratic Dirichlet `L`-Functions**: for every
negative fundamental discriminant `-D < 0` and every `s : ℂ`,
`Λ(1 - s, χ_{-D}) = D^(s - 1/2) * Λ(s, χ_{-D})`. -/
theorem quadChar_completedLFunction_one_sub (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (s : ℂ) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (_root_.UnitaryShimura.quadChar D hD).completedLFunction (1 - s) =
      (D : ℂ) ^ (s - 1 / 2) * (_root_.UnitaryShimura.quadChar D hD).completedLFunction s := by
  intro _
  have hfe := (_root_.UnitaryShimura.quadChar_isPrimitive D hD).completedLFunction_one_sub s
  rw [quadChar_inv_eq_self D hD, _root_.UnitaryShimura.quadChar_rootNumber D hD, mul_one] at hfe
  exact hfe

/-- **Uncompleted `Gammaℝ` Functional Equation for `L(s, χ_{-D})`**: away from the poles of
`Gammaℝ (s + 1)` and `Gammaℝ (2 - s)`,
`L(1 - s, χ_{-D}) = D^(s - 1/2) * (Gammaℝ (s + 1) / Gammaℝ (2 - s)) * L(s, χ_{-D})`. -/
theorem quadChar_LFunction_one_sub_gammaR (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {s : ℂ} (hG1 : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ)))
    (hG2 : ∀ n : ℕ, 2 - s ≠ -(2 * (n : ℂ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (_root_.UnitaryShimura.quadChar D hD).LFunction (1 - s) =
      (D : ℂ) ^ (s - 1 / 2) * (Gammaℝ (s + 1) / Gammaℝ (2 - s)) *
        (_root_.UnitaryShimura.quadChar D hD).LFunction s := by
  intro _
  set χ := _root_.UnitaryShimura.quadChar D hD
  have hD1 : D ≠ 1 := by have h3 := three_le_of_isFundamentalDiscr_neg hD; omega
  have hG1_ne : Gammaℝ (s + 1) ≠ 0 := mt Gammaℝ_eq_zero_iff.mp (by push Not; exact hG1)
  have hG2_ne : Gammaℝ (2 - s) ≠ 0 := mt Gammaℝ_eq_zero_iff.mp (by push Not; exact hG2)
  have h1 := χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inr hD1)
  have h2 := quadChar_completedLFunction_one_sub D hD s
  have h3 := χ.LFunction_eq_completed_div_gammaFactor s (.inr hD1)
  rw [(_root_.UnitaryShimura.quadChar_odd D hD).gammaFactor_def] at h1 h3
  have hcomp : χ.completedLFunction s = Gammaℝ (s + 1) * χ.LFunction s := by
    rw [h3, mul_div_cancel₀ _ hG1_ne]
  rw [show (D : ℂ) ^ (s - 1 / 2) * (Gammaℝ (s + 1) / Gammaℝ (2 - s)) * χ.LFunction s =
      (D : ℂ) ^ (s - 1 / 2) * (Gammaℝ (s + 1) * χ.LFunction s) / Gammaℝ (2 - s) by ring]
  rw [eq_div_iff hG2_ne, h1, show 1 - s + 1 = 2 - s by ring, div_mul_cancel₀ _ hG2_ne, h2, hcomp]

/-- **Classical `Gamma`–`sin` Functional Equation for `L(s, χ_{-D})`**: for every `s : ℂ` avoiding
the poles of `Complex.Gamma` and even integers `2n`,
`L(1 - s, χ_{-D}) = 2 * D^(s - 1/2) * (2π)^(-s) * Γ(s) * sin(πs / 2) * L(s, χ_{-D})`. -/
theorem quadChar_LFunction_one_sub_gamma_sin (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {s : ℂ} (hs_nat : ∀ m : ℕ, s ≠ -(m : ℂ)) (hs_even : ∀ n : ℤ, s / 2 ≠ (n : ℂ)) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (_root_.UnitaryShimura.quadChar D hD).LFunction (1 - s) =
      2 * (D : ℂ) ^ (s - 1 / 2) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        Complex.sin ((Real.pi : ℂ) * s / 2) *
        (_root_.UnitaryShimura.quadChar D hD).LFunction s := by
  intro _
  have hπ_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hG1 : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ)) := fun n hn ↦
    hs_nat (2 * n + 1) (by push_cast; linear_combination hn)
  have hG2 : ∀ n : ℕ, 2 - s ≠ -(2 * (n : ℂ)) := fun n hn ↦
    hs_even (n + 1 : ℤ) (by push_cast; linear_combination -hn / 2)
  have hG2_ne : Complex.Gamma (1 - s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hs_even (1 + m) (by push_cast; linear_combination -hm)
  have hs_half_ne : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hs_even (-m) (by push_cast; exact hm)
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * (s / 2)) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    exact hs_even k (mul_left_cancel₀ hπ_ne (by rw [hk, mul_comm]))
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (s / 2)
  have hdup := Complex.Gamma_mul_Gamma_add_half (s / 2)
  rw [mul_div_cancel₀ _ h2_ne] at hdup
  have hinvG2 : (Complex.Gamma (1 - s / 2))⁻¹ =
      Complex.Gamma (s / 2) * Complex.sin ((Real.pi : ℂ) * (s / 2)) / (Real.pi : ℂ) := by
    calc (Complex.Gamma (1 - s / 2))⁻¹
        = Complex.Gamma (s / 2) / (Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2)) := by
          field_simp [hs_half_ne, hG2_ne]
      _ = Complex.Gamma (s / 2) * Complex.sin ((Real.pi : ℂ) * (s / 2)) / (Real.pi : ℂ) := by
          rw [hrefl]; field_simp [hπ_ne, hsin_ne]
  have hratio : Gammaℝ (s + 1) / Gammaℝ (2 - s) =
      2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [Gammaℝ_def, Gammaℝ_def, show (2 - s) / 2 = 1 - s / 2 by ring,
      show (s + 1) / 2 = s / 2 + 1 / 2 by ring,
      show (Real.pi : ℂ) * s / 2 = (Real.pi : ℂ) * (s / 2) by ring]
    have hpi_pow : (Real.pi : ℂ) ^ (-(s + 1) / 2) / (Real.pi : ℂ) ^ (-(2 - s) / 2) =
        (Real.pi : ℂ) ^ (1 / 2 - s) := by rw [← Complex.cpow_sub _ _ hπ_ne]; congr 1; ring
    have h2pi_pow : (2 * Real.pi : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      rw [show (2 * Real.pi : ℂ) = ((2 : ℝ) : ℂ) * ((Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]; push_cast; rfl
    have h2_pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ h2_ne, Complex.cpow_one]
    have hsqrt_pi : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.ofReal_cpow Real.pi_pos.le]
    have hpi_comb : (Real.pi : ℂ) ^ (1 / 2 - s) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) / (Real.pi : ℂ) =
        (Real.pi : ℂ) ^ (-s) := by
      rw [← Complex.cpow_add _ _ hπ_ne, show (1 / 2 - s : ℂ) + 1 / 2 = 1 + (-s) by ring,
        Complex.cpow_add _ _ hπ_ne, Complex.cpow_one, mul_div_cancel_left₀ _ hπ_ne]
    calc ((Real.pi : ℂ) ^ (-(s + 1) / 2) * Complex.Gamma (s / 2 + 1 / 2)) /
          ((Real.pi : ℂ) ^ (-(2 - s) / 2) * Complex.Gamma (1 - s / 2))
        = (Real.pi : ℂ) ^ (1 / 2 - s) *
            ((Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) *
              Complex.sin ((Real.pi : ℂ) * (s / 2)) / (Real.pi : ℂ)) := by
          rw [← div_mul_div_comm, div_eq_mul_inv (Complex.Gamma (s / 2 + 1 / 2)), hpi_pow, hinvG2]
          ring
      _ = (2 * (2 : ℂ) ^ (-s)) * ((Real.pi : ℂ) ^ (1 / 2 - s) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) /
            (Real.pi : ℂ)) * Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * (s / 2)) := by
          rw [hdup, h2_pow, hsqrt_pi]; ring
      _ = 2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
            Complex.sin ((Real.pi : ℂ) * (s / 2)) := by rw [hpi_comb, h2pi_pow]; ring
  rw [quadChar_LFunction_one_sub_gammaR D hD hG1 hG2, hratio]; ring

/-- **Exact `s = 0` vs `s = 1` Functional-Equation Value Relation**:
`L(0, χ_{-D}) = (√D / π) * L(1, χ_{-D})`. -/
theorem quadChar_LFunction_zero_eq_sqrt_div_pi_mul_one (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (_root_.UnitaryShimura.quadChar D hD).LFunction 0 =
      ((Real.sqrt (D : ℝ) / Real.pi : ℝ) : ℂ) *
        (_root_.UnitaryShimura.quadChar D hD).LFunction 1 := by
  intro _
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hπ_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfe := quadChar_LFunction_one_sub_gammaR D hD (s := 1)
    (fun n hn ↦ by have := congrArg Complex.re hn; norm_num at this; linarith)
    (fun n hn ↦ by have := congrArg Complex.re hn; norm_num at this; linarith)
  rw [sub_self, show (1 : ℂ) + 1 = 2 by norm_num, show (2 : ℂ) - 1 = 1 by norm_num,
    show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (D : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) = (Real.sqrt (D : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hDpos.le, Real.sqrt_eq_rpow],
    Gammaℝ_def, Gammaℝ_def] at hfe
  have hG2_val : ((Real.pi : ℂ) ^ (-(2 : ℂ) / 2) * Complex.Gamma (2 / 2)) = (Real.pi : ℂ)⁻¹ := by
    rw [show -(2 : ℂ) / 2 = -1 by ring, show (2 : ℂ) / 2 = 1 by ring,
      Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
  have hG1_val : ((Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * Complex.Gamma (1 / 2)) = 1 := by
    rw [Complex.Gamma_one_half_eq, ← Complex.cpow_add _ _ hπ_ne,
      show -(1 : ℂ) / 2 + 1 / 2 = 0 by ring, Complex.cpow_zero]
  rw [hG2_val, hG1_val, div_one] at hfe
  simpa [div_eq_mul_inv] using hfe

/-- **Unconditional Non-Vanishing and Positivity at `s = 0` and `s = 1`**: for every negative
fundamental discriminant `-D < 0`, both `L(0, χ_{-D})` and `L(1, χ_{-D})` are strictly positive
real numbers and hence nonzero. -/
theorem quadChar_LFunction_zero_and_one_pos (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (0 < ((_root_.UnitaryShimura.quadChar D hD).LFunction 0).re ∧
        ((_root_.UnitaryShimura.quadChar D hD).LFunction 0).im = 0 ∧
        (_root_.UnitaryShimura.quadChar D hD).LFunction 0 ≠ 0) ∧
      (0 < ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re ∧
        ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).im = 0 ∧
        (_root_.UnitaryShimura.quadChar D hD).LFunction 1 ≠ 0) := by
  intro _
  have hL1 := _root_.UnitaryShimura.quadChar_LFunction_pos D hD (x := 1) le_rfl
  rw [Complex.ofReal_one] at hL1
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have h0_eq := quadChar_LFunction_zero_eq_sqrt_div_pi_mul_one D hD
  have h0_pos : 0 < ((_root_.UnitaryShimura.quadChar D hD).LFunction 0).re := by
    rw [h0_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (by positivity) hL1.1
  refine ⟨⟨h0_pos, by rw [h0_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, hL1.2, mul_zero],
    fun h0 ↦ by rw [h0, Complex.zero_re] at h0_pos; exact lt_irrefl 0 h0_pos⟩,
    ⟨hL1.1, hL1.2, fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre; linarith [hL1.1]⟩⟩

/-- **Exact Generalized Bernoulli Identification at `s = 0`**: for every negative fundamental
discriminant `-D < 0`, `L(0, χ_{-D}) = -B_{1, χ_{-D}}`. -/
theorem quadChar_LFunction_zero_eq_neg_generalizedBernoulli (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (_root_.UnitaryShimura.quadChar D hD).LFunction 0 =
      -DirichletCharacter.generalizedBernoulli (_root_.UnitaryShimura.quadChar D hD) 1 := by
  intro _
  set χ := _root_.UnitaryShimura.quadChar D hD
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hinv : χ⁻¹ = χ := quadChar_inv_eq_self D hD
  have hL := χ.two_mul_LFunction_one_eq_sum_mul_cot (_root_.UnitaryShimura.quadChar_odd D hD)
  have hcot := (_root_.UnitaryShimura.quadChar_isPrimitive D hD).sum_inv_mul_pi_mul_cot (dvd_refl D)
    (_root_.UnitaryShimura.quadChar_ne_one D hD)
  simp only [ZMod.natCast_zmod_val] at hcot
  change ∑ x : ZMod D, χ⁻¹ x * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x.val / D))) = _
    at hcot
  rw [hinv] at hcot
  simp_rw [div_mul_eq_mul_div] at hL
  rw [← Finset.sum_div, hcot, mul_div_cancel_left₀ _ hDne,
    _root_.UnitaryShimura.quadChar_gaussSum D hD] at hL
  have hL1 : χ.LFunction 1 = -((Real.pi : ℂ) * (Real.sqrt (D : ℝ) : ℂ) / (D : ℂ)) *
      DirichletCharacter.generalizedBernoulli χ 1 := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0); rw [hL]
    linear_combination (2 * (Real.pi : ℂ) * (Real.sqrt (D : ℝ) : ℂ) *
      DirichletCharacter.generalizedBernoulli χ 1 / (D : ℂ)) * Complex.I_sq
  have hsqrt_sq : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = (D : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hDpos.le, Complex.ofReal_natCast]
  rw [quadChar_LFunction_zero_eq_sqrt_div_pi_mul_one D hD, hL1]
  have hπne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  have hcomb : ((Real.sqrt (D : ℝ) : ℂ) / (Real.pi : ℂ)) *
      (-((Real.pi : ℂ) * (Real.sqrt (D : ℝ) : ℂ) / (D : ℂ)) *
        DirichletCharacter.generalizedBernoulli χ 1) =
      -((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) / (D : ℂ)) *
        DirichletCharacter.generalizedBernoulli χ 1 := by field_simp [hπne, hDne]
  rw [hcomb, hsqrt_sq, div_self hDne, neg_one_mul]

private lemma logDeriv_const_cpow_comp {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ} {a s : ℂ}
    (hg : HasDerivAt g a s) : logDeriv (fun z ↦ c ^ g z) s = a * Complex.log c := by
  rw [logDeriv_apply, (hg.const_cpow (.inl hc)).deriv]
  have : c ^ g s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hc)
  field_simp

/-- **General Logarithmic-Derivative Functional Equation for `L(s, χ_{-D})`**: at every `s : ℂ`
away from the poles of `Gammaℝ (s + 1)` and `Gammaℝ (2 - s)` where `L(s, χ_{-D}) ≠ 0`,
`(L'/L)(1 - s, χ_{-D}) + (L'/L)(s, χ_{-D}) = log (π / D) - (ψ((s + 1)/2) + ψ((2 - s)/2)) / 2`. -/
theorem logDeriv_quadChar_LFunction_one_sub (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {s : ℂ} (hG1 : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ))) (hG2 : ∀ n : ℕ, 2 - s ≠ -(2 * (n : ℂ)))
    (hLs : let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
      (_root_.UnitaryShimura.quadChar D hD).LFunction s ≠ 0) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction (1 - s) +
        logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction s =
      Complex.log ((Real.pi : ℝ) / (D : ℝ)) -
        (Complex.digamma ((s + 1) / 2) + Complex.digamma ((2 - s) / 2)) / 2 := by
  intro _
  set χ := _root_.UnitaryShimura.quadChar D hD
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hne := _root_.UnitaryShimura.quadChar_ne_one D hD
  have hG1_ne : Gammaℝ (s + 1) ≠ 0 := mt Gammaℝ_eq_zero_iff.mp (by push Not; exact hG1)
  have hG2_ne : Gammaℝ (2 - s) ≠ 0 := mt Gammaℝ_eq_zero_iff.mp (by push Not; exact hG2)
  have hGopen : ∀ f : ℂ → ℂ, Continuous f → IsOpen {z : ℂ | Gammaℝ (f z) ≠ 0} := fun f hf ↦ by
    have heq : {z : ℂ | Gammaℝ (f z) ≠ 0} = (fun z ↦ (Gammaℝ (f z))⁻¹) ⁻¹' {w : ℂ | w ≠ 0} := by
      ext z; simp
    rw [heq]; exact isOpen_ne.preimage (Complex.differentiable_Gammaℝ_inv.continuous.comp hf)
  have hfe : (fun z ↦ χ.LFunction (1 - z)) =ᶠ[𝓝 s]
      fun z ↦ (D : ℂ) ^ (z - 1 / 2) * Gammaℝ (z + 1) * (Gammaℝ (2 - z))⁻¹ * χ.LFunction z := by
    have h1 := hGopen (· + 1) (continuous_id.add continuous_const)
    have h2 := hGopen (2 - ·) (continuous_const.sub continuous_id)
    filter_upwards [(h1.inter h2).mem_nhds ⟨hG1_ne, hG2_ne⟩] with z ⟨hz1, hz2⟩
    rw [quadChar_LFunction_one_sub_gammaR D hD
      (fun n hn ↦ hz1 (Gammaℝ_eq_zero_iff.mpr ⟨n, hn⟩))
      (fun n hn ↦ hz2 (Gammaℝ_eq_zero_iff.mpr ⟨n, hn⟩)), div_eq_mul_inv]; ring
  have hld := (logDeriv_congr_nhds hfe).eq_of_nhds
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ ↦ (D : ℂ) ^ (z - 1 / 2)) s :=
    ((hasDerivAt_id' s).sub_const (1 / 2)).differentiableAt.const_cpow (.inl hDne)
  have hpow_ne : (D : ℂ) ^ (s - 1 / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hDne)
  have hd_G1_pt : DifferentiableAt ℂ Gammaℝ (s + 1) := by
    have ha := (Complex.differentiable_Gammaℝ_inv.analyticAt (s + 1)).inv (inv_ne_zero hG1_ne)
    exact (by simpa only [Pi.inv_def, inv_inv] using ha : AnalyticAt ℂ Gammaℝ _).differentiableAt
  have hd_G2_pt : DifferentiableAt ℂ Gammaℝ (2 - s) := by
    have ha := (Complex.differentiable_Gammaℝ_inv.analyticAt (2 - s)).inv (inv_ne_zero hG2_ne)
    exact (by simpa only [Pi.inv_def, inv_inv] using ha : AnalyticAt ℂ Gammaℝ _).differentiableAt
  have hd_G1 : DifferentiableAt ℂ (fun z ↦ Gammaℝ (z + 1)) s :=
    DifferentiableAt.fun_comp' s (g := Gammaℝ) (f := fun z ↦ z + 1) hd_G1_pt
      ((hasDerivAt_id' s).add_const 1).differentiableAt
  have hd_G2inv : DifferentiableAt ℂ (fun z ↦ (Gammaℝ (2 - z))⁻¹) s :=
    DifferentiableAt.fun_comp' s (g := fun w ↦ (Gammaℝ w)⁻¹) (f := fun z ↦ 2 - z)
      (Complex.differentiable_Gammaℝ_inv _) ((hasDerivAt_id' s).const_sub 2).differentiableAt
  have hld_G2inv : logDeriv (fun z ↦ (Gammaℝ (2 - z))⁻¹) s =
      Complex.digamma ((2 - s) / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
    have hinv_ld : logDeriv (fun z ↦ (Gammaℝ (2 - z))⁻¹) s =
        -logDeriv (fun z ↦ Gammaℝ (2 - z)) s := by
      simpa using logDeriv_fun_zpow (f := fun z ↦ Gammaℝ (2 - z)) (x := s)
        (DifferentiableAt.fun_comp' s (g := Gammaℝ) (f := fun z ↦ 2 - z) hd_G2_pt
          ((hasDerivAt_id' s).const_sub 2).differentiableAt) (-1)
    rw [hinv_ld, logDeriv_fun_comp (f := Gammaℝ) (g := fun z : ℂ ↦ 2 - z) hd_G2_pt (by fun_prop),
      (hasDerivAt_id' s |>.const_sub 2).deriv, mul_neg_one, neg_neg, Complex.logDeriv_Gammaℝ hG2]
  have hlog_piD : Complex.log (((Real.pi : ℝ) / (D : ℝ) : ℝ) : ℂ) =
      (Real.log Real.pi : ℂ) - Complex.log (D : ℂ) := by
    rw [← Complex.ofReal_log (by positivity), Real.log_div Real.pi_ne_zero hDpos.ne',
      Complex.ofReal_sub, Complex.ofReal_log hDpos.le, Complex.ofReal_natCast]
  rw [logDeriv_fun_comp ((DirichletCharacter.differentiable_LFunction hne) _) (by fun_prop),
    (hasDerivAt_id' s |>.const_sub 1).deriv, mul_neg_one,
    logDeriv_fun_mul (f := fun z ↦ (D : ℂ) ^ (z - 1 / 2) * Gammaℝ (z + 1) * (Gammaℝ (2 - z))⁻¹)
      (g := χ.LFunction) s (mul_ne_zero (mul_ne_zero hpow_ne hG1_ne) (inv_ne_zero hG2_ne)) hLs
      ((hd_pow.mul hd_G1).mul hd_G2inv) ((DirichletCharacter.differentiable_LFunction hne) _),
    logDeriv_fun_mul (f := fun z ↦ (D : ℂ) ^ (z - 1 / 2) * Gammaℝ (z + 1))
      (g := fun z ↦ (Gammaℝ (2 - z))⁻¹) s
      (mul_ne_zero hpow_ne hG1_ne) (inv_ne_zero hG2_ne) (hd_pow.mul hd_G1) hd_G2inv,
    logDeriv_fun_mul (f := fun z ↦ (D : ℂ) ^ (z - 1 / 2)) (g := fun z ↦ Gammaℝ (z + 1)) s
      hpow_ne hG1_ne hd_pow hd_G1,
    logDeriv_const_cpow_comp hDne ((hasDerivAt_id' s).sub_const (1 / 2)), one_mul,
    logDeriv_fun_comp (f := Gammaℝ) (g := fun z : ℂ ↦ z + 1) hd_G1_pt (by fun_prop),
    (hasDerivAt_id' s |>.add_const 1).deriv, mul_one, Complex.logDeriv_Gammaℝ hG1, hld_G2inv] at hld
  rw [show (Real.pi : ℂ) / ((D : ℝ) : ℂ) = (((Real.pi : ℝ) / (D : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    hlog_piD]
  linear_combination -hld

/-- **Exact `s = 0 ↔ s = 1` Logarithmic-Derivative Reflection Identity**: for every negative
fundamental discriminant `-D < 0` (odd or even `D`), both complex and real parts satisfy
`(L'/L)(0, χ_{-D}) + (L'/L)(1, χ_{-D}) = γ + log (2π / D)`. -/
theorem logDeriv_quadChar_zero_add_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0 +
        logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1 =
      ((Real.eulerMascheroniConstant + Real.log (2 * Real.pi / (D : ℝ)) : ℝ) : ℂ) ∧
    (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re +
        (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re =
      Real.eulerMascheroniConstant + Real.log (2 * Real.pi / (D : ℝ)) := by
  intro _
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hG1 : ∀ n : ℕ, (1 : ℂ) + 1 ≠ -(2 * (n : ℂ)) := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG2 : ∀ n : ℕ, (2 : ℂ) - 1 ≠ -(2 * (n : ℂ)) := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe := logDeriv_quadChar_LFunction_one_sub D hD hG1 hG2
    (quadChar_LFunction_zero_and_one_pos D hD).2.2.2
  rw [sub_self, show ((1 : ℂ) + 1) / 2 = 1 by ring, show ((2 : ℂ) - 1) / 2 = 1 / 2 by ring,
    Complex.digamma_one, Complex.digamma_one_half] at hfe
  have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog2πD : Complex.log ((Real.pi : ℂ) / ((D : ℝ) : ℂ)) + Complex.log 2 =
      ((Real.log (2 * Real.pi / (D : ℝ)) : ℝ) : ℂ) := by
    rw [show ((Real.pi : ℂ) / ((D : ℝ) : ℂ)) = ((Real.pi / (D : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), hlog2, ← Complex.ofReal_add,
      ← Real.log_mul (by positivity) (by norm_num : (2 : ℝ) ≠ 0),
      show Real.pi / (D : ℝ) * 2 = 2 * Real.pi / (D : ℝ) by ring]
  have hC : logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0 +
      logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1 =
      ((Real.eulerMascheroniConstant + Real.log (2 * Real.pi / (D : ℝ)) : ℝ) : ℂ) := by
    rw [hfe, Complex.ofReal_add, ← hlog2πD]
    ring
  exact ⟨hC, by simpa using congrArg Complex.re hC⟩

end FunctionalEquationAndLogDeriv

/-! ### Section 3: Unconditional Lerch–Chowla–Selberg Identity & Rational `a / D` Evaluations -/

section LerchChowlaSelbergIdentity

/-- Every negative fundamental discriminant `-D < 0` satisfies `CmPeriodFormula.IsImagQuadDisc`
at `-D`. -/
theorem isImagQuadDisc_of_isFundamentalDiscr_neg {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    IsImagQuadDisc (-(D : ℤ)) := by
  have h3 := three_le_of_isFundamentalDiscr_neg hD
  refine ⟨⟨by omega, ?_⟩, by omega⟩
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, hsq⟩ | ⟨h4, hsq, hmod⟩
  · exact .inl ⟨h1, hsq⟩
  · exact .inr ⟨h4, hmod, hsq⟩

/-- Exact pointwise agreement between `UnitaryShimura.quadChar D hD` and
`CmPeriodFormula.kroneckerSym (-D)` on all natural numbers `a : ℕ`. -/
theorem quadChar_natCast_eq_kroneckerSym (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (a : ℕ) :
    _root_.UnitaryShimura.quadChar D hD (a : ZMod D) =
      (kroneckerSym (-(D : ℤ)) a : ℂ) := by
  have h3 := three_le_of_isFundamentalDiscr_neg hD
  have haux : ∀ (m : ℕ) (hm : m = D) (χ : DirichletCharacter ℂ m),
      (DirichletCharacter.changeLevel (dvd_of_eq hm) χ) (a : ZMod D) = χ (a : ZMod m) := by
    rintro m rfl χ; rw [DirichletCharacter.changeLevel_self]
  rw [_root_.UnitaryShimura.quadChar_def, haux _ (by simp),
    show ((a : ZMod (-(D : ℤ)).natAbs) : ZMod (-(D : ℤ)).natAbs) =
      (((a : ℤ) : ZMod (-(D : ℤ)).natAbs)) by simp,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
  congr 1
  rcases eq_or_ne a 0 with rfl | ha0
  · have hkr0 : kroneckerSym (-(D : ℤ)) 0 = if (-(D : ℤ)).natAbs = 1 then 1 else 0 := rfl
    rw [Nat.cast_zero, TauCeti.kroneckerSym_zero_right, hkr0]
    simp [show (-(D : ℤ)).natAbs = D by simp, show D ≠ 1 by omega]; omega
  · have hkr : kroneckerSym (-(D : ℤ)) a =
        if a = 0 then (if (-(D : ℤ)).natAbs = 1 then 1 else 0)
        else kroneckerTwo (-(D : ℤ)) ^ (a.factorization 2) * jacobiSym (-(D : ℤ)) (ordCompl[2] a) :=
      rfl
    rw [TauCeti.kroneckerSym_of_ne_zero (-(D : ℤ)) (Int.natCast_ne_zero.mpr ha0),
      hkr, ite_eq_right ha0, Int.natAbs_natCast,
      ite_eq_right (fun h ↦ (Int.natCast_nonneg a).not_gt h.2), one_mul]
    rfl

/-- **Unconditional Class-Number Sum Identification at `s = 0`**: for every negative fundamental
discriminant `-D < 0`, `L(0, χ_{-D}) = quadDirichletLZero (-D) > 0`. -/
theorem quadChar_LFunction_zero_eq_quadDirichletLZero (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (_root_.UnitaryShimura.quadChar D hD).LFunction 0 = (quadDirichletLZero (-(D : ℤ)) : ℂ) ∧
      0 < quadDirichletLZero (-(D : ℤ)) := by
  intro _
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hB1 := DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one
    (_root_.UnitaryShimura.quadChar_ne_one D hD)
  have hsum_eq :
      ∑ x : ZMod D, _root_.UnitaryShimura.quadChar D hD x * (x.val : ℂ) =
        ∑ a ∈ Finset.Ico 1 D, (kroneckerSym (-(D : ℤ)) a : ℂ) * (a : ℂ) := by
    have hbij : ∑ x : ZMod D, _root_.UnitaryShimura.quadChar D hD x * (x.val : ℂ) =
        ∑ a ∈ Finset.range D, _root_.UnitaryShimura.quadChar D hD (a : ZMod D) * (a : ℂ) :=
      Finset.sum_bij (fun (x : ZMod D) _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
        (fun _ _ _ _ h ↦ ZMod.val_injective D h)
        (fun a ha ↦ ⟨(a : ZMod D), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩)
        (fun x _ ↦ by simp)
    rw [hbij, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos D)]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [quadChar_natCast_eq_kroneckerSym]
  have hL0 : (_root_.UnitaryShimura.quadChar D hD).LFunction 0 =
      (quadDirichletLZero (-(D : ℤ)) : ℂ) := by
    have hqL0 : quadDirichletLZero (-(D : ℤ)) =
        -(1 / (((-(D : ℤ)).natAbs : ℕ) : ℝ)) *
          ∑ a ∈ Finset.Ico 1 (-(D : ℤ)).natAbs, (a : ℝ) * (kroneckerSym (-(D : ℤ)) a : ℝ) := rfl
    rw [quadChar_LFunction_zero_eq_neg_generalizedBernoulli D hD, hqL0,
      show (-(D : ℤ)).natAbs = D by simp]
    have hB1' : DirichletCharacter.generalizedBernoulli (_root_.UnitaryShimura.quadChar D hD) 1 =
        (D : ℂ)⁻¹ * ∑ a ∈ Finset.Ico 1 D, (kroneckerSym (-(D : ℤ)) a : ℂ) * (a : ℂ) := by
      apply mul_left_cancel₀ hD_ne; rw [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul, ← hsum_eq]
      exact hB1
    rw [hB1']; push_cast; rw [neg_mul, one_div]; congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hpos : 0 < quadDirichletLZero (-(D : ℤ)) := by
    have hre := (quadChar_LFunction_zero_and_one_pos D hD).1.1; rw [hL0, Complex.ofReal_re] at hre
    exact hre
  exact ⟨hL0, hpos⟩

/-- **Unconditional Analytic Lerch Derivative of `L(s, χ_{-D})` at `s = 0`** (zero raw matching
hypothesis binders):
`L'(0, χ_{-D}) = -(log D) L(0, χ_{-D}) + ∑_{a = 1}^{D - 1} χ_{-D}(a) log Γ(a / D)`. -/
theorem deriv_quadChar_LFunction_zero_eq_lerch (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    deriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0 =
      ((-(Real.log (D : ℝ)) * quadDirichletLZero (-(D : ℤ)) +
        lerchLogGammaSum D (kroneckerSym (-(D : ℤ))) : ℝ) : ℂ) := by
  intro _
  have h3 := three_le_of_isFundamentalDiscr_neg hD
  have himag := isImagQuadDisc_of_isFundamentalDiscr_neg hD
  have hsum0 : ∑ a ∈ Finset.Ico 1 D, (kroneckerSym (-(D : ℤ)) a : ℝ) = 0 := by
    simpa [Int.natAbs_neg, Int.natAbs_natCast] using sum_kroneckerSym_eq_zero himag.1
  have hab : ∀ a ∈ Finset.Ico 1 D, 0 < (a : ℝ) / (D : ℝ) ∧ (a : ℝ) / (D : ℝ) ≤ 1 := fun a ha ↦ by
    rw [Finset.mem_Ico] at ha
    exact ⟨div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (NeZero.pos D)),
      (div_le_one (Nat.cast_pos.mpr (NeZero.pos D))).mpr (Nat.cast_le.mpr ha.2.le)⟩
  have hbridge := deriv_dirichletLFunction_zero_eq_lerch (N := D) (by omega : 1 < D)
    (_root_.UnitaryShimura.quadChar D hD) (kroneckerSym (-(D : ℤ)))
    (quadChar_natCast_eq_kroneckerSym D hD) hsum0
    (fun a ha ↦ ZMod.toAddCircle_natCast (N := D) a ▸
      hurwitzZeta_zero_eq (hab a ha).1 (hab a ha).2)
    (fun a ha ↦ ZMod.toAddCircle_natCast (N := D) a ▸
      deriv_hurwitzZeta_zero_eq (hab a ha).1 (hab a ha).2)
  have hqL0_eq : dirichletLZero D (kroneckerSym (-(D : ℤ))) = quadDirichletLZero (-(D : ℤ)) := by
    have hDabs : (-(D : ℤ)).natAbs = D := by simp
    change dirichletLZero D (kroneckerSym (-(D : ℤ))) =
      dirichletLZero (-(D : ℤ)).natAbs (kroneckerSym (-(D : ℤ)))
    rw [hDabs]
  rw [hbridge, dirichletLDerivZero_eq_logGammaSum hsum0, hqL0_eq]

/-- **Unconditional Analytic Lerch–Chowla–Selberg Theorem at `s = 0` and `s = 1`** (zero raw
matching-hypothesis binders): for every negative fundamental discriminant `-D < 0`:
1. `Re (L'/L)(0, χ_{-D}) = quadLogDerivZero (-D)` and
   `Re (L'/L)(0, χ_{-D}) = -log D + (∑ χ_{-D}(a) log Γ(a/D)) / L(0, χ_{-D})`,
2. `Re (L'/L)(1, χ_{-D}) = γ + log (2π) - (∑ χ_{-D}(a) log Γ(a/D)) / L(0, χ_{-D})`,
3. `chowlaSelbergLogPeriod D hD = Re (L'/L)(0, χ_{-D}) + (1 / 2) log D`,
4. `chowlaSelbergLogPeriod D hD = 2 log (chowlaSelbergPeriod (-D)) + log (2π)`,
5. `faltingsHeightConst D hD = -log (2π * chowlaSelbergPeriod (-D))`. -/
theorem lerch_chowla_selberg_logDeriv_identity (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re =
        quadLogDerivZero (-(D : ℤ)) ∧
      (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re =
        -Real.log (D : ℝ) +
          lerchLogGammaSum D (kroneckerSym (-(D : ℤ))) / quadDirichletLZero (-(D : ℤ)) ∧
      (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re =
        Real.eulerMascheroniConstant + Real.log (2 * Real.pi) -
          lerchLogGammaSum D (kroneckerSym (-(D : ℤ))) / quadDirichletLZero (-(D : ℤ)) ∧
      chowlaSelbergLogPeriod D hD =
        (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re +
          (1 / 2 : ℝ) * Real.log (D : ℝ) ∧
      chowlaSelbergLogPeriod D hD =
        2 * Real.log (chowlaSelbergPeriod (-(D : ℤ))) + Real.log (2 * Real.pi) ∧
      _root_.UnitaryShimura.faltingsHeightConst D hD =
        -Real.log (2 * Real.pi * chowlaSelbergPeriod (-(D : ℤ))) := by
  intro _
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have himag := isImagQuadDisc_of_isFundamentalDiscr_neg hD
  obtain ⟨hL0_eq, hL0_pos⟩ := quadChar_LFunction_zero_eq_quadDirichletLZero D hD
  have hld0 : (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re =
      -Real.log (D : ℝ) +
        lerchLogGammaSum D (kroneckerSym (-(D : ℤ))) / quadDirichletLZero (-(D : ℤ)) := by
    rw [logDeriv_apply, deriv_quadChar_LFunction_zero_eq_lerch D hD, hL0_eq, ← Complex.ofReal_div,
      Complex.ofReal_re]
    field_simp [hL0_pos.ne']
  have hqlog : quadLogDerivZero (-(D : ℤ)) =
      -Real.log (D : ℝ) +
        lerchLogGammaSum D (kroneckerSym (-(D : ℤ))) / quadDirichletLZero (-(D : ℤ)) := by
    have hqdef : quadLogDerivZero (-(D : ℤ)) =
        quadDirichletLDerivZero (-(D : ℤ)) / quadDirichletLZero (-(D : ℤ)) := rfl
    rw [hqdef, quadDirichletLDerivZero_eq_logGammaSum himag.1]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    field_simp [hL0_pos.ne']
  have hfe := (logDeriv_quadChar_zero_add_one D hD).2
  have hlog_div : Real.log (2 * Real.pi / (D : ℝ)) = Real.log (2 * Real.pi) - Real.log (D : ℝ) :=
    Real.log_div (by positivity) hDpos.ne'
  have hcs_log : chowlaSelbergLogPeriod D hD =
      (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 0).re +
        (1 / 2 : ℝ) * Real.log (D : ℝ) := by
    rw [chowlaSelbergLogPeriod_def,
      Real.log_div (by positivity) (Real.sqrt_pos.mpr hDpos).ne', Real.log_sqrt hDpos.le]
    linarith [hfe, hlog_div]
  have hcs_per : chowlaSelbergLogPeriod D hD =
      2 * Real.log (chowlaSelbergPeriod (-(D : ℤ))) + Real.log (2 * Real.pi) := by
    have hinv := quadLogDerivZero_eq_log_chowlaSelbergPeriod himag.1 hL0_pos
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hinv
    linarith [hcs_log, hld0, hqlog, hinv]
  have hfalt : _root_.UnitaryShimura.faltingsHeightConst D hD =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-(D : ℤ))) := by
    rw [_root_.UnitaryShimura.faltingsHeightConst_def,
      show 4 * Real.pi ^ 2 * (D : ℝ) = (2 * Real.pi) ^ 2 * (D : ℝ) by ring,
      Real.log_mul (by positivity) hDpos.ne', Real.log_pow,
      Real.log_mul (by positivity) (chowlaSelbergPeriod_pos himag.1.ne_zero).ne']
    push_cast; linarith [hcs_log, hcs_per]
  exact ⟨hld0.trans hqlog.symm, hld0, by linarith [hfe, hlog_div, hld0], hcs_log, hcs_per, hfalt⟩

/-- **Rational-Argument Digamma Reflection Formula**: for `1 ≤ a < D`,
`ψ((D - a) / D) - ψ(a / D) = π * cot (π * a / D)`. -/
theorem digamma_rational_reflection {D a : ℕ} (ha : 1 ≤ a) (haD : a < D) :
    Complex.digamma (((D - a : ℕ) : ℂ) / (D : ℂ)) -
        Complex.digamma ((a : ℂ) / (D : ℂ)) =
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a : ℂ) / (D : ℂ))) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnotint : ∀ n : ℤ, ((a : ℂ) / (D : ℂ)) ≠ (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.div_natCast_re, Complex.natCast_re, Complex.intCast_re] at hre
    have hlt : (a : ℝ) / (D : ℝ) < 1 := (div_lt_one hDpos).mpr (Nat.cast_lt.mpr haD)
    have hgt : (0 : ℝ) < (a : ℝ) / (D : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < a)) hDpos
    have h0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    have h1 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  have href := Complex.digamma_one_sub hnotint
  rw [show (1 : ℂ) - (a : ℂ) / (D : ℂ) = ((D - a : ℕ) : ℂ) / (D : ℂ) by
    rw [Nat.cast_sub haD.le]; field_simp [hDne]] at href
  linear_combination href

/-- **Weighted Odd-Character Rational Digamma Identity**: for every negative fundamental
discriminant `-D < 0`,
`∑_{a = 1}^{D - 1} χ_{-D}(a) * ψ(a / D) = -D * L(1, χ_{-D}) = -π √D * L(0, χ_{-D})`. -/
theorem sum_quadChar_mul_digamma_rational (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    ∑ a ∈ Finset.Ico 1 D,
        _root_.UnitaryShimura.quadChar D hD (a : ZMod D) *
          Complex.digamma ((a : ℂ) / (D : ℂ)) =
      -(D : ℂ) * (_root_.UnitaryShimura.quadChar D hD).LFunction 1 := by
  intro _
  set χ := _root_.UnitaryShimura.quadChar D hD
  have hD3 := three_le_of_isFundamentalDiscr_neg hD
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hodd := _root_.UnitaryShimura.quadChar_odd D hD
  have hrev : ∑ a ∈ Finset.Ico 1 D, χ (a : ZMod D) * Complex.digamma ((a : ℂ) / (D : ℂ)) =
      -∑ a ∈ Finset.Ico 1 D, χ (a : ZMod D) * Complex.digamma (((D - a : ℕ) : ℂ) / (D : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun a _ ↦ D - a)
      (fun a ha ↦ by rw [Finset.mem_Ico] at ha ⊢; omega)
      (fun a₁ ha₁ a₂ ha₂ heq ↦ by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun b hb ↦ ⟨D - b, by rw [Finset.mem_Ico] at hb ⊢; omega,
        by rw [Finset.mem_Ico] at hb; omega⟩)
      fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    rw [show ((D - a : ℕ) : ZMod D) = -(a : ZMod D) by
        rw [Nat.cast_sub ha.2.le, ZMod.natCast_self, zero_sub],
      hodd.eval_neg, show D - (D - a) = a by omega]; ring
  have h2sum : 2 * ∑ a ∈ Finset.Ico 1 D, χ (a : ZMod D) * Complex.digamma ((a : ℂ) / (D : ℂ)) =
      -∑ a ∈ Finset.Ico 1 D,
        χ (a : ZMod D) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a : ℂ) / (D : ℂ)))) := by
    have hpair : 2 * ∑ a ∈ Finset.Ico 1 D, χ (a : ZMod D) * Complex.digamma ((a : ℂ) / (D : ℂ)) =
        ∑ a ∈ Finset.Ico 1 D, χ (a : ZMod D) * (Complex.digamma ((a : ℂ) / (D : ℂ)) -
          Complex.digamma (((D - a : ℕ) : ℂ) / (D : ℂ))) := by
      rw [two_mul]; conv_lhs => arg 2; rw [hrev]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpair, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    linear_combination -χ (a : ZMod D) * digamma_rational_reflection ha.1 ha.2
  have hcot_eq : ∑ a ∈ Finset.Ico 1 D,
        χ (a : ZMod D) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a : ℂ) / (D : ℂ)))) =
      2 * (D : ℂ) * χ.LFunction 1 := by
    have hL := χ.two_mul_LFunction_one_eq_sum_mul_cot hodd
    have hbij : ∑ x : ZMod D, χ x / (D : ℂ) *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((x.val : ℂ) / (D : ℂ)))) =
        (D : ℂ)⁻¹ * ∑ a ∈ Finset.Ico 1 D, χ (a : ZMod D) *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a : ℂ) / (D : ℂ)))) := by
      rw [Finset.mul_sum]
      have hr := Finset.sum_bij (s := (Finset.univ : Finset (ZMod D))) (t := Finset.range D)
        (f := fun x : ZMod D ↦ χ x / (D : ℂ) *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((x.val : ℂ) / (D : ℂ)))))
        (g := fun a : ℕ ↦ (D : ℂ)⁻¹ * (χ (a : ZMod D) *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a : ℂ) / (D : ℂ))))))
        (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
        (fun _ _ _ _ h ↦ ZMod.val_injective D h)
        (fun a ha ↦ ⟨(a : ZMod D), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩)
        (fun x _ ↦ by rw [ZMod.natCast_zmod_val, div_eq_inv_mul]; ring)
      rw [hr, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos D)]
      simp [χ.map_zero' (by omega : D ≠ 1)]
    rw [hbij] at hL; apply mul_left_cancel₀ (inv_ne_zero hDne); rw [← hL]; field_simp [hDne]
  rw [hcot_eq] at h2sum; apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  linear_combination h2sum

/-- **Exact Rational Digamma Values at `1 / 4` and `3 / 4`** via Legendre duplication and Euler
reflection: `ψ(1/4) = -γ - 3 log 2 - π/2` and `ψ(3/4) = -γ - 3 log 2 + π/2`. -/
theorem digamma_quarter_values :
    Complex.digamma (1 / 4 : ℂ) =
        -(Real.eulerMascheroniConstant : ℂ) - 3 * Complex.log 2 - (Real.pi : ℂ) / 2 ∧
      Complex.digamma (3 / 4 : ℂ) =
        -(Real.eulerMascheroniConstant : ℂ) - 3 * Complex.log 2 + (Real.pi : ℂ) / 2 := by
  have hdup := Complex.digamma_two_mul (s := (1 / 4 : ℂ)) fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show 2 * (1 / 4 : ℂ) = 1 / 2 by ring, show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by ring,
    Complex.digamma_one_half] at hdup
  have href := digamma_rational_reflection (D := 4) (a := 1) (by omega) (by omega)
  have hcot4 : Complex.cot ((Real.pi : ℂ) * (1 / 4 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, Complex.cot,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [show (((4 - 1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)) = 3 / 4 by norm_num,
    show (((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)) = 1 / 4 by norm_num, hcot4, mul_one] at href
  exact ⟨by linear_combination -hdup - (1 / 2 : ℂ) * href,
    by linear_combination -hdup + (1 / 2 : ℂ) * href⟩

/-- **Exact Rational Digamma Reflection Difference at `1 / 3` and `2 / 3`**:
`ψ(1 / 3) - ψ(2 / 3) = -π / √3`. -/
theorem digamma_third_diff :
    Complex.digamma (1 / 3 : ℂ) - Complex.digamma (2 / 3 : ℂ) =
      -(Real.pi : ℂ) / (Real.sqrt 3 : ℂ) := by
  have href := digamma_rational_reflection (D := 3) (a := 1) (by omega) (by omega)
  have hcot3 : Complex.cot ((Real.pi : ℂ) * (1 / 3 : ℂ)) = (Real.sqrt 3 : ℂ)⁻¹ := by
    rw [show (Real.pi : ℂ) * (1 / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring, Complex.cot,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast; field_simp [hsqrt3]
  rw [show (((3 - 1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) = 2 / 3 by norm_num,
    show (((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) = 1 / 3 by norm_num, hcot3, ← div_eq_mul_inv] at href
  linear_combination -href

/-- Concrete negative fundamental discriminants `D = 3, 4, 7`. -/
theorem isFundamentalDiscr_neg_three_four_seven :
    Int.IsFundamentalDiscr (-(3 : ℤ)) ∧ Int.IsFundamentalDiscr (-(4 : ℤ)) ∧
      Int.IsFundamentalDiscr (-(7 : ℤ)) :=
  ⟨Int.isFundamentalDiscr_iff_squarefree.mpr
      (.inl ⟨by norm_num, (Nat.prime_iff_prime_int.mp Nat.prime_three).squarefree.neg⟩),
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (.inr ⟨by norm_num, squarefree_one.neg, .inr (by norm_num)⟩),
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (.inl ⟨by norm_num, (Nat.prime_iff_prime_int.mp (by norm_num)).squarefree.neg⟩)⟩

private lemma quadChar_LFunction_one_of_zero {D : ℕ} [NeZero D]
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {c : ℝ}
    (hL0 : (_root_.UnitaryShimura.quadChar D hD).LFunction 0 = (c : ℂ)) :
    (_root_.UnitaryShimura.quadChar D hD).LFunction 1 =
      ((c * Real.pi / Real.sqrt (D : ℝ) : ℝ) : ℂ) := by
  have h01 := quadChar_LFunction_zero_eq_sqrt_div_pi_mul_one D hD; dsimp only at h01
  have hsqrt_ne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))).ne'
  have hπ_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ (div_ne_zero hsqrt_ne hπ_ne)
  rw [show ((Real.sqrt (D : ℝ) / Real.pi : ℝ) : ℂ) = (Real.sqrt (D : ℝ) : ℂ) / (Real.pi : ℂ) by
    push_cast; rfl] at h01
  rw [← h01, hL0]; push_cast; field_simp [hsqrt_ne, hπ_ne]

/-- **Closed Lerch–Chowla–Selberg Evaluation for `D = 3` (`K = ℚ(√(-3))`)**. -/
theorem lerch_chowla_selberg_eval_three :
    let h3 := isFundamentalDiscr_neg_three_four_seven.1
    (_root_.UnitaryShimura.quadChar 3 h3).LFunction 0 = 1 / 3 ∧
      (_root_.UnitaryShimura.quadChar 3 h3).LFunction 1 =
        ((Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) ∧
      (logDeriv (_root_.UnitaryShimura.quadChar 3 h3).LFunction 0).re =
        6 * Real.log (Real.Gamma (1 / 3)) - 3 * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * Real.log 3 ∧
      (logDeriv (_root_.UnitaryShimura.quadChar 3 h3).LFunction 1).re =
        Real.eulerMascheroniConstant + 4 * Real.log (2 * Real.pi) -
          (3 / 2 : ℝ) * Real.log 3 - 6 * Real.log (Real.Gamma (1 / 3)) := by
  set h3 := isFundamentalDiscr_neg_three_four_seven.1
  have hL0 : (_root_.UnitaryShimura.quadChar 3 h3).LFunction 0 = ((1 / 3 : ℝ) : ℂ) := by
    rw [(quadChar_LFunction_zero_eq_quadDirichletLZero 3 h3).1,
      show -(3 : ℕ) = (-3 : ℤ) by norm_num, quadDirichletLZero_neg_three]
  have hid := lerch_chowla_selberg_logDeriv_identity 3 h3
  have hg : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog_per : Real.log (chowlaSelbergPeriod (-3)) =
      (1 / 2 : ℝ) * Real.log 3 + 3 * Real.log (Real.Gamma (1 / 3)) -
        2 * Real.log (2 * Real.pi) := by
    rw [chowlaSelbergPeriod_neg_three, show (4 : ℝ) * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' (pow_pos hg 3).ne',
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.log_pow, Real.log_pow]; push_cast; ring
  have hld0 : (logDeriv (_root_.UnitaryShimura.quadChar 3 h3).LFunction 0).re =
      6 * Real.log (Real.Gamma (1 / 3)) - 3 * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log 3 := by
    have h1 := hid.2.2.2.1; have h2 := hid.2.2.2.2.1
    push_cast at h1 h2; linarith [h1, h2, hlog_per]
  have hfe := (logDeriv_quadChar_zero_add_one 3 h3).2
  rw [Nat.cast_ofNat, Real.log_div (by positivity) (by norm_num : (3 : ℝ) ≠ 0)] at hfe
  exact ⟨by simpa using hL0, by rw [quadChar_LFunction_one_of_zero h3 hL0]; push_cast; ring,
    hld0, by linarith⟩

/-- **Closed Lerch–Chowla–Selberg Evaluation for `D = 4` (`K = ℚ(i)`)**. -/
theorem lerch_chowla_selberg_eval_four :
    let h4 := isFundamentalDiscr_neg_three_four_seven.2.1
    (_root_.UnitaryShimura.quadChar 4 h4).LFunction 0 = 1 / 2 ∧
      (_root_.UnitaryShimura.quadChar 4 h4).LFunction 1 = ((Real.pi / 4 : ℝ) : ℂ) ∧
      (logDeriv (_root_.UnitaryShimura.quadChar 4 h4).LFunction 0).re =
        4 * Real.log (Real.Gamma (1 / 4)) - 2 * Real.log Real.pi - 3 * Real.log 2 ∧
      (logDeriv (_root_.UnitaryShimura.quadChar 4 h4).LFunction 1).re =
        Real.eulerMascheroniConstant + 3 * Real.log Real.pi + 2 * Real.log 2 -
          4 * Real.log (Real.Gamma (1 / 4)) := by
  set h4 := isFundamentalDiscr_neg_three_four_seven.2.1
  have hL0 : (_root_.UnitaryShimura.quadChar 4 h4).LFunction 0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [(quadChar_LFunction_zero_eq_quadDirichletLZero 4 h4).1,
      show -(4 : ℕ) = (-4 : ℤ) by norm_num, quadDirichletLZero_neg_four]
  have hid := lerch_chowla_selberg_logDeriv_identity 4 h4
  have hg : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
  have hlog2π : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  have hlog_per : Real.log (chowlaSelbergPeriod (-4)) =
      2 * Real.log (Real.Gamma (1 / 4)) - (3 / 2 : ℝ) * Real.log Real.pi -
        (3 / 2 : ℝ) * Real.log 2 := by
    rw [chowlaSelbergPeriod_neg_four, Real.log_div (pow_pos hg 2).ne' (by positivity),
      Real.log_pow, Real.log_rpow (by positivity), hlog2π]; push_cast; ring
  have hld0 : (logDeriv (_root_.UnitaryShimura.quadChar 4 h4).LFunction 0).re =
      4 * Real.log (Real.Gamma (1 / 4)) - 2 * Real.log Real.pi - 3 * Real.log 2 := by
    have h1 := hid.2.2.2.1; have h2 := hid.2.2.2.2.1
    push_cast at h1 h2; linarith [h1, h2, hlog_per, hlog4, hlog2π]
  have hfe := (logDeriv_quadChar_zero_add_one 4 h4).2
  rw [Nat.cast_ofNat, Real.log_div (by positivity) (by norm_num : (4 : ℝ) ≠ 0)] at hfe
  refine ⟨by simpa using hL0, ?_, hld0, by linarith [hfe, hlog4, hlog2π]⟩
  rw [quadChar_LFunction_one_of_zero h4 hL0, show Real.sqrt ((4 : ℕ) : ℝ) = 2 by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; push_cast; ring

/-- **Closed Lerch–Chowla–Selberg Evaluation for `D = 7` (`K = ℚ(√(-7))`)**. -/
theorem lerch_chowla_selberg_eval_seven :
    let h7 := isFundamentalDiscr_neg_three_four_seven.2.2
    (_root_.UnitaryShimura.quadChar 7 h7).LFunction 0 = 1 ∧
      (_root_.UnitaryShimura.quadChar 7 h7).LFunction 1 =
        ((Real.pi / Real.sqrt 7 : ℝ) : ℂ) ∧
      (logDeriv (_root_.UnitaryShimura.quadChar 7 h7).LFunction 0).re =
        2 * (Real.log (Real.Gamma (1 / 7)) + Real.log (Real.Gamma (2 / 7)) +
          Real.log (Real.Gamma (4 / 7))) - 3 * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * Real.log 7 ∧
      (logDeriv (_root_.UnitaryShimura.quadChar 7 h7).LFunction 1).re =
        Real.eulerMascheroniConstant + 4 * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * Real.log 7 -
          2 * (Real.log (Real.Gamma (1 / 7)) + Real.log (Real.Gamma (2 / 7)) +
            Real.log (Real.Gamma (4 / 7))) := by
  set h7 := isFundamentalDiscr_neg_three_four_seven.2.2
  have hL0 : (_root_.UnitaryShimura.quadChar 7 h7).LFunction 0 = ((1 : ℝ) : ℂ) := by
    rw [(quadChar_LFunction_zero_eq_quadDirichletLZero 7 h7).1,
      show -(7 : ℕ) = (-7 : ℤ) by norm_num, quadDirichletLZero_neg_seven]
  have hid := lerch_chowla_selberg_logDeriv_identity 7 h7
  have hg1 : 0 < Real.Gamma (1 / 7) := Real.Gamma_pos_of_pos (by norm_num)
  have hg2 : 0 < Real.Gamma (2 / 7) := Real.Gamma_pos_of_pos (by norm_num)
  have hg4 : 0 < Real.Gamma (4 / 7) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog_per : Real.log (chowlaSelbergPeriod (-7)) =
      Real.log (Real.Gamma (1 / 7)) + Real.log (Real.Gamma (2 / 7)) +
        Real.log (Real.Gamma (4 / 7)) - 2 * Real.log (2 * Real.pi) := by
    rw [chowlaSelbergPeriod_neg_seven, show (4 : ℝ) * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (mul_pos hg1 hg2).ne' hg4.ne', Real.log_mul hg1.ne' hg2.ne', Real.log_pow]
    push_cast; ring
  have hld0 : (logDeriv (_root_.UnitaryShimura.quadChar 7 h7).LFunction 0).re =
      2 * (Real.log (Real.Gamma (1 / 7)) + Real.log (Real.Gamma (2 / 7)) +
        Real.log (Real.Gamma (4 / 7))) - 3 * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log 7 := by
    have h1 := hid.2.2.2.1; have h2 := hid.2.2.2.2.1
    push_cast at h1 h2; linarith [h1, h2, hlog_per]
  have hfe := (logDeriv_quadChar_zero_add_one 7 h7).2
  rw [Nat.cast_ofNat, Real.log_div (by positivity) (by norm_num : (7 : ℝ) ≠ 0)] at hfe
  exact ⟨by simpa using hL0, by rw [quadChar_LFunction_one_of_zero h7 hL0]; push_cast; ring,
    hld0, by linarith⟩

end LerchChowlaSelbergIdentity

/-! ### Section 4: Drop-One Sharpness Probes and Closed `0`-Binder Realizations -/

section SharpnessAndWitnesses

/-- **Drop-One Sharpness (Dropping Negative Discriminant / Odd Parity)**: for every non-trivial
positive fundamental discriminant `D ≥ 2` (even real quadratic character `realQuadChar D hD`),
`L(0, realQuadChar D hD) = 0`, showing that non-vanishing at `s = 0` and the `s = 0 ↔ s = 1`
logarithmic-derivative reflection strictly fail without the imaginary quadratic hypothesis `-D < 0`.
-/
theorem realQuadChar_LFunction_zero_eq_zero {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ))
    (hD2 : 2 ≤ D) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    (realQuadChar D hD).LFunction 0 = 0 := by
  intro _
  have h1 := (realQuadChar D hD).LFunction_eq_completed_div_gammaFactor 0 (.inr (by omega))
  rw [(realQuadChar_even D hD).gammaFactor_def, Gammaℝ_def] at h1
  simp only [neg_zero, zero_div, Complex.cpow_zero, one_mul, Complex.Gamma_zero, div_zero] at h1
  exact h1

/-- **Drop-One Sharpness (Dropping Primitivity / Fundamental Discriminant)**: lifting the primitive
odd character `χ_{-4}` modulo `4` to the imprimitive level-`12` character `χ_{4→12}` multiplies
`L(0)` by the Euler factor `1 - χ_{-4}(3) = 2`, strictly refuting `L(0) = (√12 / π) L(1)`. -/
theorem imprimitive_mod12_refutes_primitive_zero_one :
    let h4 := isFundamentalDiscr_neg_three_four_seven.2.1
    let χ12 : DirichletCharacter ℂ 12 :=
      DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12)
        (_root_.UnitaryShimura.quadChar 4 h4)
    χ12.LFunction 0 = 1 ∧
      χ12.LFunction 1 = ((Real.pi / 3 : ℝ) : ℂ) ∧
      χ12.LFunction 0 ≠ ((Real.sqrt 12 / Real.pi : ℝ) : ℂ) * χ12.LFunction 1 := by
  set h4 := isFundamentalDiscr_neg_three_four_seven.2.1
  set χ4 := _root_.UnitaryShimura.quadChar 4 h4
  set χ12 : DirichletCharacter ℂ 12 := DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) χ4
  have hpf12 : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num), Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three]
    ext p; simp
  have hχ4_2 : χ4 (2 : ZMod 4) = 0 := by
    rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by norm_num, quadChar_natCast_eq_kroneckerSym 4 h4 2,
      show -(4 : ℕ) = (-4 : ℤ) by norm_num, kroneckerSym_neg_four_evals.2.1, Int.cast_zero]
  have hχ4_3 : χ4 (3 : ZMod 4) = -1 := by
    rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by norm_num, quadChar_natCast_eq_kroneckerSym 4 h4 3,
      show -(4 : ℕ) = (-4 : ℤ) by norm_num, kroneckerSym_neg_four_evals.2.2,
      Int.cast_neg, Int.cast_one]
  have hL0_12 : χ12.LFunction 0 = 1 := by
    rw [DirichletCharacter.LFunction_changeLevel (by norm_num : 4 ∣ 12) χ4
        (.inl (_root_.UnitaryShimura.quadChar_ne_one 4 h4)),
      hpf12, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3), lerch_chowla_selberg_eval_four.1]
    simp only [neg_zero, Complex.cpow_zero, mul_one, Nat.cast_ofNat, hχ4_2, hχ4_3]; norm_num
  have hL1_12 : χ12.LFunction 1 = ((Real.pi / 3 : ℝ) : ℂ) := by
    rw [DirichletCharacter.LFunction_changeLevel (by norm_num : 4 ∣ 12) χ4
        (.inl (_root_.UnitaryShimura.quadChar_ne_one 4 h4)),
      hpf12, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3), lerch_chowla_selberg_eval_four.2.1]
    simp only [Complex.cpow_neg_one, Nat.cast_ofNat, hχ4_2, hχ4_3]; push_cast; ring
  have hne : χ12.LFunction 0 ≠ ((Real.sqrt 12 / Real.pi : ℝ) : ℂ) * χ12.LFunction 1 := by
    intro heq; rw [hL0_12, hL1_12, ← Complex.ofReal_mul] at heq
    have hre := congrArg Complex.re heq; simp only [Complex.one_re, Complex.ofReal_re] at hre
    rw [show Real.sqrt 12 / Real.pi * (Real.pi / 3) = Real.sqrt 12 / 3 by
      field_simp [Real.pi_ne_zero]] at hre
    have hsq : Real.sqrt 12 ^ 2 = 9 := by nlinarith [hre]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)] at hsq; norm_num at hsq
  exact ⟨hL0_12, hL1_12, hne⟩

/-- Closed `0`-binder realization for `D = 3, 4, 7`, rational digamma at `D = 4`, and `D = 5`
sharpness. -/
private example :
    let h3 := isFundamentalDiscr_neg_three_four_seven.1
    let h4 := isFundamentalDiscr_neg_three_four_seven.2.1
    let h7 := isFundamentalDiscr_neg_three_four_seven.2.2
    let h5 := isFundamentalDiscr_real_ground.1
    (_root_.UnitaryShimura.quadChar 3 h3).LFunction 0 = 1 / 3 ∧
      (_root_.UnitaryShimura.quadChar 4 h4).LFunction 0 = 1 / 2 ∧
      (_root_.UnitaryShimura.quadChar 7 h7).LFunction 0 = 1 ∧
      (∑ a ∈ Finset.Ico (1 : ℕ) 4,
          _root_.UnitaryShimura.quadChar 4 h4 (a : ZMod 4) *
            Complex.digamma ((a : ℂ) / 4)) = -(Real.pi : ℂ) ∧
      (realQuadChar 5 h5).LFunction 0 = 0 := by
  set h4 := isFundamentalDiscr_neg_three_four_seven.2.1
  have hdig4 : (∑ a ∈ Finset.Ico (1 : ℕ) 4, _root_.UnitaryShimura.quadChar 4 h4 (a : ZMod 4) *
      Complex.digamma ((a : ℂ) / 4)) = -(Real.pi : ℂ) := by
    have hs := sum_quadChar_mul_digamma_rational 4 h4
    dsimp only at hs; rw [lerch_chowla_selberg_eval_four.2.1] at hs; push_cast at hs
    simpa [show -((4 : ℂ) * ((Real.pi : ℂ) / 4)) = -(Real.pi : ℂ) by ring] using hs
  exact ⟨lerch_chowla_selberg_eval_three.1, lerch_chowla_selberg_eval_four.1,
    lerch_chowla_selberg_eval_seven.1, hdig4,
    realQuadChar_LFunction_zero_eq_zero isFundamentalDiscr_real_ground.1 (by norm_num)⟩

end SharpnessAndWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.PrimeDeconvolution.LerchChowlaSelberg
