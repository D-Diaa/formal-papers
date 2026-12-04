/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.BihariInverse
public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Discrete, Implicit, Perov–Ou-Iang, and Nonlinear Bihari–Osgood Grönwall Inequalities

This module develops a self-contained suite of discrete and nonlinear integral comparison
inequalities on canonical real and Lebesgue-integral carriers, together with exact saturation
witnesses, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Variable-step explicit discrete Grönwall**: finite-horizon product bounds from `0` and from an
   arbitrary starting index `n₀ ≤ n`, together with the standard exponential upper bound.
2. **Implicit discrete Grönwall**: variable-step and constant-coefficient backward-Euler recurrence
   bounds, plus the explicit exponential estimate under the half-step condition `0 ≤ τ * a ≤ 1 / 2`.
3. **Discrete summation Grönwall**: finite-horizon product, nondecreasing-forcing, and exponential
   bounds for sequences satisfying `u k ≤ c k + ∑ j ∈ range k, a j * u j`.
4. **Perov–Bernoulli and Ou-Iang integral inequalities**: measurable `L¹` power-law (`0 ≤ p < 1`)
   and quadratic (`p = 1 / 2`) integral comparison estimates via absolute continuity.
5. **General Bihari–Osgood integral inequalities**: a unified measurable `L¹` Bihari bound not
   requiring Osgood divergence at `0` (covering sublinear power laws, superlinear blow-up bounds,
   and Osgood moduli), the `c = 0` Osgood vanishing theorem, explicit sublinear and superlinear
   power-law estimates, and the canonical logarithmic Osgood modulus `r ↦ r * log (e / r)` on
   `(0, 1]` with its closed-form double-exponential Bihari bound and vanishing corollary.
6. **Saturation witnesses**: exact equality witnesses for the discrete product inequality, the
   Ou-Iang quadratic integral inequality, and the logarithmic Bihari–Osgood inequality.

## Main definitions

* `PaperLib.Analysis.ODE.GronwallToolbox.osgoodLogModulus`: canonical logarithmic Osgood modulus
  `r * Real.log (Real.exp 1 / r)` on `(0, 1]`.

## Main results

* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_prod_Ico`: variable-step discrete
  Grönwall inequality on `[n₀, n)`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_prod`: finite-horizon variable-step
  discrete Grönwall inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_exp`: exponential discrete Grönwall
  inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_implicit`: variable-step implicit
  discrete Grönwall inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_implicit_const`: constant-step implicit
  discrete Grönwall inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_implicit_exp`: exponential implicit
  discrete Grönwall bound.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_sum_prod`: discrete summation Grönwall
  product bound.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_sum_nondec`: discrete summation Grönwall
  for nondecreasing forcing `c`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_sum_exp`: exponential discrete summation
  Grönwall bound.
* `PaperLib.Analysis.ODE.GronwallToolbox.perov_bernoulli_integral`: measurable `L¹`
  Perov–Bernoulli inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.ou_iang_integral`: measurable `L¹` Ou-Iang quadratic
  integral inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.bihari_osgood_integral`: general measurable `L¹` Bihari
  integral inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.bihari_osgood_vanishing`: `c = 0` vanishing under an
  Osgood modulus.
* `PaperLib.Analysis.ODE.GronwallToolbox.bihari_power_sublinear`: sublinear power-law Bihari
  inequality (`0 < p < 1`).
* `PaperLib.Analysis.ODE.GronwallToolbox.bihari_power_superlinear`: superlinear power-law Bihari
  inequality (`1 < p`).
* `PaperLib.Analysis.ODE.GronwallToolbox.isOsgoodModulus_osgoodLogModulus`: Osgood-modulus proof
  for `osgoodLogModulus`.
* `PaperLib.Analysis.ODE.GronwallToolbox.bihari_osgood_log`: closed-form logarithmic
  Bihari–Osgood inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.bihari_osgood_log_vanishing`: `c = 0` vanishing for
  `osgoodLogModulus`.
* `PaperLib.Analysis.ODE.GronwallToolbox.gronwall_discrete_prod_saturation`: equality witness for
  discrete Grönwall.
* `PaperLib.Analysis.ODE.GronwallToolbox.ou_iang_integral_saturation`: equality witness for Ou-Iang
  inequality.
* `PaperLib.Analysis.ODE.GronwallToolbox.bihari_osgood_log_saturation`: equality witness for
  logarithmic Bihari–Osgood.

## References

* [T. H. Gronwall, *Note on the derivatives with respect to a parameter of the solutions of a
  system of differential equations*][Gronwall_1919] (1919), Annals of Mathematics 20(4),
  292–296, doi:10.2307/1967124.
* I. Bihari, *A generalization of a lemma of Bellman and its application to uniqueness problems of
  differential equations*, Acta Math. Acad. Sci. Hungar. 7 (1956), 81–94,
  doi:10.1007/bf02022967.
* W. F. Osgood, *Beweis der Existenz einer Lösung der Differentialgleichung dy/dx = f(x, y) ohne
  Hinzunahme der Cauchy-Lipschitz'schen Bedingung*, Monatsh. Math. Phys. 9 (1898), 331–345.
* W. Walter, *Differential and Integral Inequalities*, Springer, 1970,
  doi:10.1007/978-3-642-86405-6, ISBN 978-3-642-86407-0.
* D. Andrica and T. M. Rassias, *Differential and Integral Inequalities*, Springer, 2019,
  doi:10.1007/978-3-030-27407-8, ISBN 978-3-030-27406-1.
* D. S. Clark, *Short proof of a discrete Gronwall inequality*, Discrete Appl. Math. 16 (1987),
  279–281; J. G. Heywood and R. Rannacher, *Finite-element approximation of the nonstationary
  Navier–Stokes problem. Part IV: Error analysis for second-order time discretization*,
  SIAM J. Numer. Anal. 27 (1990), 353–384; A. I. Perov (1959); L. Ou-Iang (1957).

## Tags

Gronwall inequality, discrete Gronwall, Bihari-Osgood inequality, Perov-Bernoulli inequality,
Ou-Iang inequality
-/

public section

namespace PaperLib.Analysis.ODE.GronwallToolbox

open scoped Topology
open MeasureTheory Set Filter

/-! ### 1. Variable-step explicit discrete Grönwall inequalities -/

/-- **Variable-step discrete Grönwall inequality on `[n₀, n)`.**
If `0 ≤ 1 + a k` and `u (k + 1) ≤ (1 + a k) * u k + b k` for all `k ∈ Finset.Ico n₀ n`, then
`u n ≤ u n₀ * ∏ i ∈ Finset.Ico n₀ n, (1 + a i) + ∑ k ∈ Finset.Ico n₀ n, b k * ∏ i ∈ Ico (k+1) n,
(1 + a i)`. -/
theorem gronwall_discrete_prod_Ico {u a b : ℕ → ℝ} {n₀ n : ℕ} (hn : n₀ ≤ n)
    (ha : ∀ k ∈ Finset.Ico n₀ n, 0 ≤ 1 + a k)
    (hu : ∀ k ∈ Finset.Ico n₀ n, u (k + 1) ≤ (1 + a k) * u k + b k) :
    u n ≤ u n₀ * ∏ i ∈ Finset.Ico n₀ n, (1 + a i) +
      ∑ k ∈ Finset.Ico n₀ n, b k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have ha_m : ∀ k ∈ Finset.Ico n₀ m, 0 ≤ 1 + a k := fun k hk ↦
      ha k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
        (Finset.mem_Ico.mp hk).2.trans (Nat.lt_succ_self m)⟩)
    have hu_m : ∀ k ∈ Finset.Ico n₀ m, u (k + 1) ≤ (1 + a k) * u k + b k := fun k hk ↦
      hu k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
        (Finset.mem_Ico.mp hk).2.trans (Nat.lt_succ_self m)⟩)
    have hm_mem : m ∈ Finset.Ico n₀ (m + 1) := Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩
    have hstep := hu m hm_mem
    have hcoeff := ha m hm_mem
    have hih := ih ha_m hu_m
    calc u (m + 1)
        ≤ (1 + a m) * u m + b m := hstep
      _ ≤ (1 + a m) * (u n₀ * ∏ i ∈ Finset.Ico n₀ m, (1 + a i) +
            ∑ k ∈ Finset.Ico n₀ m, b k * ∏ i ∈ Finset.Ico (k + 1) m, (1 + a i)) + b m := by
          gcongr
      _ = u n₀ * ((∏ i ∈ Finset.Ico n₀ m, (1 + a i)) * (1 + a m)) +
            ((∑ k ∈ Finset.Ico n₀ m,
              b k * ((∏ i ∈ Finset.Ico (k + 1) m, (1 + a i)) * (1 + a m))) + b m * 1) := by
          rw [mul_add, Finset.mul_sum, add_assoc]
          congr 1
          · ring
          · congr 1
            · apply Finset.sum_congr rfl
              intro k _
              ring
            · ring
      _ = u n₀ * ∏ i ∈ Finset.Ico n₀ (m + 1), (1 + a i) +
            ∑ k ∈ Finset.Ico n₀ (m + 1), b k * ∏ i ∈ Finset.Ico (k + 1) (m + 1), (1 + a i) := by
          rw [Finset.prod_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, Finset.Ico_self,
            Finset.prod_empty]
          congr 2
          apply Finset.sum_congr rfl
          intro k hk
          have hk1 : k + 1 ≤ m := (Finset.mem_Ico.mp hk).2
          rw [Finset.prod_Ico_succ_top hk1]

/-- **Finite-horizon variable-step discrete Grönwall inequality.**
If `0 ≤ 1 + a k` and `u (k + 1) ≤ (1 + a k) * u k + b k` for all `k < n`, then
`u n ≤ u 0 * ∏ i ∈ Finset.range n, (1 + a i) + ∑ k ∈ Finset.range n, b k * ∏ i ∈ Ico (k+1) n,
(1 + a i)`. -/
theorem gronwall_discrete_prod {u a b : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k < n, 0 ≤ 1 + a k)
    (hu : ∀ k < n, u (k + 1) ≤ (1 + a k) * u k + b k) :
    u n ≤ u 0 * ∏ i ∈ Finset.range n, (1 + a i) +
      ∑ k ∈ Finset.range n, b k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) := by
  have h := gronwall_discrete_prod_Ico (Nat.zero_le n)
    (fun k hk ↦ ha k (Finset.mem_Ico.mp hk).2)
    (fun k hk ↦ hu k (Finset.mem_Ico.mp hk).2)
  simpa only [Nat.Ico_zero_eq_range] using h

private lemma prod_one_add_le_exp_sum {a : ℕ → ℝ} {s : Finset ℕ}
    (ha : ∀ k ∈ s, 0 ≤ a k) :
    ∏ i ∈ s, (1 + a i) ≤ Real.exp (∑ i ∈ s, a i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi ↦ by linarith [ha i hi])
    (fun i _ ↦ by linarith [Real.add_one_le_exp (a i)])

/-- **Exponential discrete Grönwall inequality.**
If `0 ≤ u 0`, `0 ≤ a k`, `0 ≤ b k`, and `u (k + 1) ≤ (1 + a k) * u k + b k` for all `k < n`, then
`u n ≤ Real.exp (∑ k ∈ Finset.range n, a k) * (u 0 + ∑ k ∈ Finset.range n, b k)`. -/
theorem gronwall_discrete_exp {u a b : ℕ → ℝ} {n : ℕ}
    (hu0 : 0 ≤ u 0)
    (ha : ∀ k < n, 0 ≤ a k)
    (hb : ∀ k < n, 0 ≤ b k)
    (hu : ∀ k < n, u (k + 1) ≤ (1 + a k) * u k + b k) :
    u n ≤ Real.exp (∑ k ∈ Finset.range n, a k) * (u 0 + ∑ k ∈ Finset.range n, b k) := by
  have hprod := gronwall_discrete_prod (fun k hk ↦ by linarith [ha k hk]) hu
  have h1 : ∏ i ∈ Finset.range n, (1 + a i) ≤ Real.exp (∑ i ∈ Finset.range n, a i) :=
    prod_one_add_le_exp_sum (fun i hi ↦ ha i (Finset.mem_range.mp hi))
  have h2 : ∑ k ∈ Finset.range n, b k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) ≤
      ∑ k ∈ Finset.range n, b k * Real.exp (∑ i ∈ Finset.range n, a i) := by
    apply Finset.sum_le_sum
    intro k hk
    have hbk : 0 ≤ b k := hb k (Finset.mem_range.mp hk)
    have hsub : Finset.Ico (k + 1) n ⊆ Finset.range n := fun i hi ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    have hpi : ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) ≤ Real.exp (∑ i ∈ Finset.range n, a i) :=
      (prod_one_add_le_exp_sum fun i hi ↦ ha i (Finset.mem_Ico.mp hi).2).trans
        (Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun i hi _ ↦ ha i (Finset.mem_range.mp hi)))
    exact mul_le_mul_of_nonneg_left hpi hbk
  calc u n
      ≤ u 0 * ∏ i ∈ Finset.range n, (1 + a i) +
          ∑ k ∈ Finset.range n, b k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) := hprod
    _ ≤ u 0 * Real.exp (∑ i ∈ Finset.range n, a i) +
          ∑ k ∈ Finset.range n, b k * Real.exp (∑ i ∈ Finset.range n, a i) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hu0) h2
    _ = Real.exp (∑ k ∈ Finset.range n, a k) * (u 0 + ∑ k ∈ Finset.range n, b k) := by
        rw [← Finset.sum_mul]
        ring

/-! ### 2. Implicit discrete Grönwall inequalities -/

/-- **Variable-step implicit discrete Grönwall inequality.**
If `0 < 1 - τ * a k` and `(1 - τ * a k) * u (k + 1) ≤ u k + τ * b k` for all `k < n`, then
`u n ≤ u 0 * ∏ i ∈ Finset.range n, (1 - τ * a i)⁻¹ + ∑ k ∈ Finset.range n, (τ * b k) * ∏ i ∈
Finset.Ico k n, (1 - τ * a i)⁻¹`. -/
theorem gronwall_discrete_implicit {u a b : ℕ → ℝ} {τ : ℝ} {n : ℕ}
    (hstep : ∀ k < n, 0 < 1 - τ * a k)
    (hu : ∀ k < n, (1 - τ * a k) * u (k + 1) ≤ u k + τ * b k) :
    u n ≤ u 0 * ∏ i ∈ Finset.range n, (1 - τ * a i)⁻¹ +
      ∑ k ∈ Finset.range n, (τ * b k) * ∏ i ∈ Finset.Ico k n, (1 - τ * a i)⁻¹ := by
  let a' : ℕ → ℝ := fun k ↦ (1 - τ * a k)⁻¹ - 1
  let b' : ℕ → ℝ := fun k ↦ (τ * b k) * (1 - τ * a k)⁻¹
  have ha' : ∀ k < n, 0 ≤ 1 + a' k := fun k hk ↦ by
    dsimp only [a']
    rw [add_sub_cancel]
    exact inv_nonneg.mpr (hstep k hk).le
  have hu' : ∀ k < n, u (k + 1) ≤ (1 + a' k) * u k + b' k := fun k hk ↦ by
    have hpos := hstep k hk
    have hdiv := mul_le_mul_of_nonneg_left (hu k hk) (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hdiv
    dsimp only [a', b']
    linarith
  have hprod := gronwall_discrete_prod ha' hu'
  have hsimp_a : ∀ i, 1 + a' i = (1 - τ * a i)⁻¹ := fun i ↦ by
    dsimp only [a']
    ring
  calc u n
      ≤ u 0 * ∏ i ∈ Finset.range n, (1 + a' i) +
          ∑ k ∈ Finset.range n, b' k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a' i) := hprod
    _ = u 0 * ∏ i ∈ Finset.range n, (1 - τ * a i)⁻¹ +
          ∑ k ∈ Finset.range n, (τ * b k) * ∏ i ∈ Finset.Ico k n, (1 - τ * a i)⁻¹ := by
        simp_rw [hsimp_a]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        dsimp only [b']
        have hins : insert k (Finset.Ico (k + 1) n) = Finset.Ico k n := by
          ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [mul_assoc, ← hins, Finset.prod_insert (by simp)]

/-- **Constant-coefficient implicit discrete Grönwall inequality.**
If `τ * a < 1` and `(1 - τ * a) * u (k + 1) ≤ u k + τ * b` for all `k < n`, then
`u n ≤ (1 - τ * a)⁻¹ ^ n * u 0 + ∑ k ∈ Finset.range n, (τ * b) * (1 - τ * a)⁻¹ ^ (n - k)`. -/
theorem gronwall_discrete_implicit_const {u : ℕ → ℝ} {τ a b : ℝ} {n : ℕ}
    (hstep : τ * a < 1)
    (hu : ∀ k < n, (1 - τ * a) * u (k + 1) ≤ u k + τ * b) :
    u n ≤ (1 - τ * a)⁻¹ ^ n * u 0 +
      ∑ k ∈ Finset.range n, (τ * b) * (1 - τ * a)⁻¹ ^ (n - k) := by
  have h := gronwall_discrete_implicit (a := fun _ ↦ a) (b := fun _ ↦ b)
    (fun _ _ ↦ sub_pos.mpr hstep) hu
  simpa [Finset.prod_const, Nat.card_Ico, mul_comm] using h

/-- **Exponential implicit discrete Grönwall inequality.**
Under the step-size restriction `0 ≤ τ * a ≤ 1 / 2` with `0 ≤ u 0` and `0 ≤ τ * b`, any sequence
satisfying `(1 - τ * a) * u (k + 1) ≤ u k + τ * b` for all `k < n` obeys
`u n ≤ Real.exp (2 * (n : ℝ) * (τ * a)) * (u 0 + 2 * (n : ℝ) * (τ * b))`. -/
theorem gronwall_discrete_implicit_exp {u : ℕ → ℝ} {τ a b : ℝ} {n : ℕ}
    (hu0 : 0 ≤ u 0) (hb : 0 ≤ τ * b) (ha0 : 0 ≤ τ * a) (ha : τ * a ≤ 1 / 2)
    (hu : ∀ k < n, (1 - τ * a) * u (k + 1) ≤ u k + τ * b) :
    u n ≤ Real.exp (2 * (n : ℝ) * (τ * a)) * (u 0 + 2 * (n : ℝ) * (τ * b)) := by
  have hpos : 0 < 1 - τ * a := by linarith
  have hinv_le_two : (1 - τ * a)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hinv_le_add : (1 - τ * a)⁻¹ ≤ 1 + 2 * (τ * a) := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have hinv_le_exp : (1 - τ * a)⁻¹ ≤ Real.exp (2 * (τ * a)) :=
    hinv_le_add.trans (by linarith [Real.add_one_le_exp (2 * (τ * a))])
  have hinv_ge_one : 1 ≤ (1 - τ * a)⁻¹ := by
    rw [one_le_inv₀ hpos]
    linarith
  have hconst := gronwall_discrete_implicit_const (by linarith : τ * a < 1) hu
  have hpow_le : (1 - τ * a)⁻¹ ^ n ≤ Real.exp (2 * (n : ℝ) * (τ * a)) := by
    calc (1 - τ * a)⁻¹ ^ n
        ≤ (Real.exp (2 * (τ * a))) ^ n := pow_le_pow_left₀ (by linarith) hinv_le_exp n
      _ = Real.exp ((n : ℝ) * (2 * (τ * a))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (2 * (n : ℝ) * (τ * a)) := by ring_nf
  have hsum_le : ∑ k ∈ Finset.range n, (τ * b) * (1 - τ * a)⁻¹ ^ (n - k) ≤
      Real.exp (2 * (n : ℝ) * (τ * a)) * (2 * (n : ℝ) * (τ * b)) := by
    have hterm : ∀ k ∈ Finset.range n,
        (τ * b) * (1 - τ * a)⁻¹ ^ (n - k) ≤
          Real.exp (2 * (n : ℝ) * (τ * a)) * (2 * (τ * b)) := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hnk_pos : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
      have hnk_sub : n - k = (n - k - 1) + 1 := (Nat.sub_add_cancel hnk_pos).symm
      have hpow_k : (1 - τ * a)⁻¹ ^ (n - k) ≤ Real.exp (2 * (n : ℝ) * (τ * a)) * 2 := by
        rw [hnk_sub, pow_succ]
        have h1 : (1 - τ * a)⁻¹ ^ (n - k - 1) ≤ (1 - τ * a)⁻¹ ^ n :=
          pow_le_pow_right₀ hinv_ge_one (by omega)
        exact mul_le_mul (h1.trans hpow_le) hinv_le_two (by linarith) (Real.exp_nonneg _)
      calc (τ * b) * (1 - τ * a)⁻¹ ^ (n - k)
          ≤ (τ * b) * (Real.exp (2 * (n : ℝ) * (τ * a)) * 2) :=
            mul_le_mul_of_nonneg_left hpow_k hb
        _ = Real.exp (2 * (n : ℝ) * (τ * a)) * (2 * (τ * b)) := by ring
    calc ∑ k ∈ Finset.range n, (τ * b) * (1 - τ * a)⁻¹ ^ (n - k)
        ≤ ∑ _k ∈ Finset.range n, Real.exp (2 * (n : ℝ) * (τ * a)) * (2 * (τ * b)) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (Real.exp (2 * (n : ℝ) * (τ * a)) * (2 * (τ * b))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = Real.exp (2 * (n : ℝ) * (τ * a)) * (2 * (n : ℝ) * (τ * b)) := by ring
  calc u n
      ≤ (1 - τ * a)⁻¹ ^ n * u 0 +
          ∑ k ∈ Finset.range n, (τ * b) * (1 - τ * a)⁻¹ ^ (n - k) := hconst
    _ ≤ Real.exp (2 * (n : ℝ) * (τ * a)) * u 0 +
          Real.exp (2 * (n : ℝ) * (τ * a)) * (2 * (n : ℝ) * (τ * b)) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow_le hu0) hsum_le
    _ = Real.exp (2 * (n : ℝ) * (τ * a)) * (u 0 + 2 * (n : ℝ) * (τ * b)) := by ring

/-! ### 3. Discrete summation Grönwall inequalities -/

/-- **Discrete summation Grönwall inequality (product form).**
If `0 ≤ a k` for all `k < n` and `u k ≤ c k + ∑ j ∈ Finset.range k, a j * u j` for all `k ≤ n`,
then `u n ≤ c n + ∑ k ∈ Finset.range n, c k * a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i)`. -/
theorem gronwall_discrete_sum_prod {u a c : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k < n, 0 ≤ a k)
    (hu : ∀ k ≤ n, u k ≤ c k + ∑ j ∈ Finset.range k, a j * u j) :
    u n ≤ c n + ∑ k ∈ Finset.range n, c k * a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, a j * u j
  have hS0 : S 0 = 0 := by simp [S]
  have hSstep : ∀ k < n, S (k + 1) ≤ (1 + a k) * S k + c k * a k := fun k hk ↦ by
    have hrec : S (k + 1) = S k + a k * u k := Finset.sum_range_succ _ k
    have huk := hu k hk.le
    have hak := ha k hk
    nlinarith
  have hSn := gronwall_discrete_prod (u := S) (a := a) (b := fun k ↦ c k * a k)
    (fun k hk ↦ by linarith [ha k hk]) hSstep
  rw [hS0, zero_mul, zero_add] at hSn
  exact (hu n le_rfl).trans (add_le_add_right hSn (c n))

private lemma one_add_sum_mul_prod_Ico (a : ℕ → ℝ) (n : ℕ) :
    1 + ∑ k ∈ Finset.range n, a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) =
      ∏ k ∈ Finset.range n, (1 + a k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
      Finset.prod_range_succ]
    have hsplit : ∑ k ∈ Finset.range m, a k * ∏ i ∈ Finset.Ico (k + 1) (m + 1), (1 + a i) =
        (∑ k ∈ Finset.range m, a k * ∏ i ∈ Finset.Ico (k + 1) m, (1 + a i)) * (1 + a m) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : k + 1 ≤ m := Finset.mem_range.mp hk
      rw [Finset.prod_Ico_succ_top hk1, mul_assoc]
    rw [hsplit, ← ih]
    ring

/-- **Discrete summation Grönwall inequality for nondecreasing forcing.**
If `0 ≤ a k` for `k < n`, `c` is nondecreasing on `{0, …, n}`, and
`u k ≤ c k + ∑ j ∈ Finset.range k, a j * u j` for `k ≤ n`, then
`u n ≤ c n * ∏ k ∈ Finset.range n, (1 + a k)`. -/
theorem gronwall_discrete_sum_nondec {u a c : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k < n, 0 ≤ a k)
    (hc : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j)
    (hu : ∀ k ≤ n, u k ≤ c k + ∑ j ∈ Finset.range k, a j * u j) :
    u n ≤ c n * ∏ k ∈ Finset.range n, (1 + a k) := by
  have hprod := gronwall_discrete_sum_prod ha hu
  have hsum : ∑ k ∈ Finset.range n, c k * a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) ≤
      ∑ k ∈ Finset.range n, c n * (a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hck : c k ≤ c n := hc k n hkn.le le_rfl
    have hnonneg : 0 ≤ a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) :=
      mul_nonneg (ha k hkn) (Finset.prod_nonneg fun i hi ↦ by
        linarith [ha i (Finset.mem_Ico.mp hi).2])
    calc c k * a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i)
        = c k * (a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i)) := mul_assoc _ _ _
      _ ≤ c n * (a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i)) :=
          mul_le_mul_of_nonneg_right hck hnonneg
  calc u n
      ≤ c n + ∑ k ∈ Finset.range n, c k * a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) := hprod
    _ ≤ c n + ∑ k ∈ Finset.range n, c n * (a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i)) :=
        add_le_add_right hsum (c n)
    _ = c n * (1 + ∑ k ∈ Finset.range n, a k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i)) := by
        rw [← Finset.mul_sum]; ring
    _ = c n * ∏ k ∈ Finset.range n, (1 + a k) := by rw [one_add_sum_mul_prod_Ico]

/-- **Exponential discrete summation Grönwall inequality.**
Under the hypotheses of `gronwall_discrete_sum_nondec` with `0 ≤ c n`,
`u n ≤ c n * Real.exp (∑ k ∈ Finset.range n, a k)`. -/
theorem gronwall_discrete_sum_exp {u a c : ℕ → ℝ} {n : ℕ}
    (ha : ∀ k < n, 0 ≤ a k)
    (hc : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j)
    (hcn : 0 ≤ c n)
    (hu : ∀ k ≤ n, u k ≤ c k + ∑ j ∈ Finset.range k, a j * u j) :
    u n ≤ c n * Real.exp (∑ k ∈ Finset.range n, a k) :=
  (gronwall_discrete_sum_nondec ha hc hu).trans
    (mul_le_mul_of_nonneg_left
      (prod_one_add_le_exp_sum fun k hk ↦ ha k (Finset.mem_range.mp hk)) hcn)

/-! ### 4. Perov--Bernoulli and Ou-Iang integral inequalities -/

private lemma uIcc_subset_uIcc_of_mem_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) :
    uIcc a t ⊆ uIcc a b := by
  rw [uIcc_of_le ht.1, uIcc_of_le hab]
  exact Icc_subset_Icc_right ht.2

private lemma absolutelyContinuousOnInterval_const_add_integral {g : ℝ → ℝ} {a t c : ℝ}
    (hg : IntervalIntegrable g volume a t) :
    AbsolutelyContinuousOnInterval (fun s ↦ c + ∫ r in a..s, g r) a t := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a t :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hint := hg.absolutelyContinuousOnInterval_intervalIntegral' (left_mem_uIcc (a := a) (b := t))
  exact hconst.add hint

private lemma ae_hasDerivAt_const_add_integral {g : ℝ → ℝ} {a t c : ℝ}
    (hg : IntervalIntegrable g volume a t) :
    ∀ᵐ s, s ∈ uIoc a t → HasDerivAt (fun x ↦ c + ∫ r in a..x, g r) (g s) s := by
  filter_upwards [hg.ae_hasDerivAt_integral] with s hs hmem
  have hd := hs (uIoc_subset_uIcc hmem) a left_mem_uIcc
  simpa using hd.const_add c

/-- **Perov--Bernoulli integral inequality (`0 ≤ p < 1`).**
Let `a ≤ b`, `0 ≤ p < 1`, `0 ≤ c`, `u ≥ 0` on `[a, b]`, and `f ≥ 0` interval-integrable on `[a, b]`
with `s ↦ f s * u s ^ p` interval-integrable on `[a, b]`. If
`u t ≤ c + ∫ s in a..t, f s * u s ^ p` for all `t ∈ [a, b]`, then
`u t ≤ (c ^ (1 - p) + (1 - p) * ∫ s in a..t, f s) ^ (1 / (1 - p))` for all `t ∈ [a, b]`. -/
theorem perov_bernoulli_integral {u f : ℝ → ℝ} {a b c p : ℝ}
    (hab : a ≤ b) (hp0 : 0 ≤ p) (hp1 : p < 1) (hc : 0 ≤ c)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hf_int : IntervalIntegrable f volume a b)
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hfu_int : IntervalIntegrable (fun s ↦ f s * u s ^ p) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, f s * u s ^ p) :
    ∀ t ∈ Icc a b,
      u t ≤ (c ^ (1 - p) + (1 - p) * ∫ s in a..t, f s) ^ (1 / (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_of_mem_Icc hab ht
  have hfu_t : IntervalIntegrable (fun s ↦ f s * u s ^ p) volume a t := hfu_int.mono_set hsub
  have hf_t : IntervalIntegrable f volume a t := hf_int.mono_set hsub
  -- Step 1: Shift `c` by `ε > 0` so `V ≥ c + ε > 0`, then apply AC-FTC to `V ^ (1 - p)`.
  have h_eps : ∀ ε > 0,
      u t ^ (1 - p) ≤ (c + ε) ^ (1 - p) + (1 - p) * ∫ s in a..t, f s := by
    intro ε hε
    let V : ℝ → ℝ := fun s ↦ (c + ε) + ∫ r in a..s, f r * u r ^ p
    have hV_ge : ∀ s ∈ Icc a t, c + ε ≤ V s := fun s hs ↦
      le_add_of_nonneg_right <| intervalIntegral.integral_nonneg hs.1 fun r hr ↦
        mul_nonneg (hf0 r ⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩)
          (Real.rpow_nonneg (hu0 r ⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩) p)
    have hV_pos : ∀ s ∈ uIcc a t, 0 < V s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      linarith [hV_ge s hs]
    have hV_ac : AbsolutelyContinuousOnInterval V a t :=
      absolutelyContinuousOnInterval_const_add_integral hfu_t
    have hV_deriv : ∀ᵐ s, s ∈ uIoc a t → HasDerivAt V (f s * u s ^ p) s :=
      ae_hasDerivAt_const_add_integral hfu_t
    let φ : ℝ → ℝ := fun x ↦ x ^ (1 - p)
    have hφ_cd : ∀ x ∈ V '' uIcc a t, ContDiffAt ℝ 1 φ x := by
      rintro x ⟨s, hs, rfl⟩
      exact Real.contDiffAt_rpow_const_of_ne (hV_pos s hs).ne'
    have hW_ac : AbsolutelyContinuousOnInterval (φ ∘ V) a t :=
      hV_ac.comp_of_contDiffAt hφ_cd
    have hW_deriv : ∀ᵐ s, s ∈ uIoc a t →
        HasDerivAt (φ ∘ V) ((1 - p) * V s ^ (-p) * (f s * u s ^ p)) s := by
      filter_upwards [hV_deriv] with s hs hmem
      have hpos : 0 < V s := hV_pos s (uIoc_subset_uIcc hmem)
      have hφ' : HasDerivAt φ ((1 - p) * V s ^ (-p)) (V s) := by
        convert Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hpos.ne') using 1
        ring_nf
      exact hφ'.comp s (hs hmem)
    have hW_int : IntervalIntegrable (fun s ↦ (1 - p) * V s ^ (-p) * (f s * u s ^ p)) volume a t :=
      hW_ac.intervalIntegrable_of_ae_hasDerivAt hW_deriv
    have hW_ftc : ∫ s in a..t, (1 - p) * V s ^ (-p) * (f s * u s ^ p) =
        (φ ∘ V) t - (φ ∘ V) a :=
      hW_ac.integral_eq_sub_of_ae_hasDerivAt hW_deriv
    have hmono : ∫ s in a..t, (1 - p) * V s ^ (-p) * (f s * u s ^ p) ≤
        ∫ s in a..t, (1 - p) * f s := by
      apply intervalIntegral.integral_mono_on ht.1 hW_int (hf_t.const_mul (1 - p))
      intro s hs
      have hsab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have hVs_pos : 0 < V s := hV_pos s (by rwa [uIcc_of_le ht.1])
      have hus_le_Vs : u s ≤ V s := by
        have := hle s hsab
        dsimp only [V]
        linarith
      have hpow : u s ^ p ≤ V s ^ p := Real.rpow_le_rpow (hu0 s hsab) hus_le_Vs hp0
      have hprod_le : V s ^ (-p) * u s ^ p ≤ 1 := by
        calc V s ^ (-p) * u s ^ p
            ≤ V s ^ (-p) * V s ^ p :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hVs_pos.le _)
          _ = V s ^ (-p + p) := (Real.rpow_add hVs_pos (-p) p).symm
          _ = 1 := by simp
      calc (1 - p) * V s ^ (-p) * (f s * u s ^ p)
          = (1 - p) * f s * (V s ^ (-p) * u s ^ p) := by ring
        _ ≤ (1 - p) * f s * 1 :=
            mul_le_mul_of_nonneg_left hprod_le (mul_nonneg h1p.le (hf0 s hsab))
        _ = (1 - p) * f s := mul_one _
    have hVa : V a = c + ε := by simp [V]
    have hVt_bound : V t ^ (1 - p) ≤ (c + ε) ^ (1 - p) + (1 - p) * ∫ s in a..t, f s := by
      rw [hW_ftc, Function.comp_apply, Function.comp_apply, hVa,
        intervalIntegral.integral_const_mul] at hmono
      dsimp only [φ] at hmono
      linarith
    have hut_le_Vt : u t ≤ V t := by
      have := hle t ht
      dsimp only [V]
      linarith
    exact (Real.rpow_le_rpow (hu0 t ht) hut_le_Vt h1p.le).trans hVt_bound
  -- Step 2: Send `ε → 0⁺` by continuity of `x ↦ x ^ (1 - p)` on `[0, ∞)`.
  have hlim : Tendsto (fun ε : ℝ ↦ (c + ε) ^ (1 - p) + (1 - p) * ∫ s in a..t, f s)
      (𝓝[>] 0) (𝓝 (c ^ (1 - p) + (1 - p) * ∫ s in a..t, f s)) := by
    have hc_tend : Tendsto (fun ε : ℝ ↦ c + ε) (𝓝[>] 0) (𝓝 c) := by
      have h0 : Tendsto (fun ε : ℝ ↦ c + ε) (𝓝 0) (𝓝 (c + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact (((Real.continuous_rpow_const h1p.le).tendsto c).comp hc_tend).add tendsto_const_nhds
  have hpow_le : u t ^ (1 - p) ≤ c ^ (1 - p) + (1 - p) * ∫ s in a..t, f s :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)
  -- Step 3: Invert the positive power `1 - p`.
  calc u t
      = (u t ^ (1 - p)) ^ (1 / (1 - p)) := by
        rw [one_div, Real.rpow_rpow_inv (hu0 t ht) h1p.ne']
    _ ≤ (c ^ (1 - p) + (1 - p) * ∫ s in a..t, f s) ^ (1 / (1 - p)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hu0 t ht) _) hpow_le (by positivity)

/-- **Ou-Iang quadratic integral inequality.**
Let `a ≤ b`, `0 ≤ c`, `u ≥ 0` on `[a, b]`, and `f ≥ 0` interval-integrable on `[a, b]` with
`s ↦ f s * u s` interval-integrable on `[a, b]`. If
`u t ^ 2 ≤ c ^ 2 + 2 * ∫ s in a..t, f s * u s` for all `t ∈ [a, b]`, then
`u t ≤ c + ∫ s in a..t, f s` for all `t ∈ [a, b]`. -/
theorem ou_iang_integral {u f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hf_int : IntervalIntegrable f volume a b)
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hfu_int : IntervalIntegrable (fun s ↦ f s * u s) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ^ 2 ≤ c ^ 2 + 2 * ∫ s in a..t, f s * u s) :
    ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, f s := by
  have heq : ∀ s ∈ Icc a b, (2 * f s) * (u s ^ 2) ^ ((1 : ℝ) / 2) = 2 * (f s * u s) := by
    intro s hs
    have hsqrt : (u s ^ 2) ^ ((1 : ℝ) / 2) = u s := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hu0 s hs)]
    rw [hsqrt]
    ring
  have hfu'_int :
      IntervalIntegrable (fun s ↦ (2 * f s) * (u s ^ 2) ^ ((1 : ℝ) / 2)) volume a b := by
    apply (hfu_int.const_mul 2).congr
    intro s hs
    rw [uIoc_of_le hab] at hs
    exact (heq s (Ioc_subset_Icc_self hs)).symm
  have hle' : ∀ t ∈ Icc a b,
      u t ^ 2 ≤ c ^ 2 + ∫ s in a..t, (2 * f s) * (u s ^ 2) ^ ((1 : ℝ) / 2) := by
    intro t ht
    have hcongr : ∫ s in a..t, (2 * f s) * (u s ^ 2) ^ ((1 : ℝ) / 2) =
        2 * ∫ s in a..t, f s * u s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact heq s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hcongr]
    exact hle t ht
  have hperov := perov_bernoulli_integral (u := fun s ↦ u s ^ 2) (f := fun s ↦ 2 * f s)
    (c := c ^ 2) (p := (1 : ℝ) / 2) hab (by norm_num) (by norm_num) (sq_nonneg c)
    (fun s _ ↦ sq_nonneg (u s)) (hf_int.const_mul 2)
    (fun s hs ↦ mul_nonneg (by norm_num) (hf0 s hs)) hfu'_int hle'
  intro t ht
  have hsq := hperov t ht
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hinv : (1 : ℝ) / (1 - 1 / 2) = (2 : ℝ) := by norm_num
  have hc_sqrt : (c ^ 2) ^ ((1 : ℝ) / 2) = c := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hc]
  rw [hinv, h12, hc_sqrt, intervalIntegral.integral_const_mul] at hsq
  have hrhs_eq : c + 1 / 2 * (2 * ∫ s in a..t, f s) = c + ∫ s in a..t, f s := by ring
  rw [hrhs_eq, Real.rpow_two] at hsq
  have hrhs_nn : 0 ≤ c + ∫ s in a..t, f s :=
    add_nonneg hc (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hf0 s ⟨hs.1, hs.2.trans ht.2⟩)
  nlinarith [sq_nonneg (u t - (c + ∫ s in a..t, f s)), hu0 t ht]

/-! ### 5. General Bihari--Osgood inequalities, power laws, and logarithmic modulus -/

private lemma contDiffAt_one_bihariPrimitive {w : ℝ → ℝ} {r₀ x : ℝ}
    (hr₀ : 0 < r₀) (hx : 0 < x)
    (hw_cont : ContinuousOn w (Ioi 0))
    (hw_pos : ∀ r > 0, 0 < w r) :
    ContDiffAt ℝ 1 (ODE.bihariPrimitive w r₀) x := by
  rw [contDiffAt_one_iff]
  refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (w y)⁻¹,
    Ioi 0, Ioi_mem_nhds hx, ?_, ?_⟩
  · have hinv : ContinuousOn (fun y ↦ (w y)⁻¹) (Ioi 0) :=
      hw_cont.inv₀ (fun y hy ↦ (hw_pos y hy).ne')
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous).comp_continuousOn hinv
  · intro y hy
    exact (ODE.hasDerivAt_bihariPrimitive hr₀ hy hw_cont hw_pos).hasFDerivAt

/-- **General measurable `L¹` Bihari--Osgood integral inequality (without Osgood divergence).**
Let `a ≤ b`, `0 < c`, `0 < r₀`, `u ≥ 0` on `[a, b]`, `β ≥ 0` interval-integrable on `[a, b]`, and
`w : ℝ → ℝ` nondecreasing on `[0, ∞)`, continuous and strictly positive on `(0, ∞)` with `0 ≤ w 0`.
If `s ↦ β s * w (u s)` is interval-integrable on `[a, b]` and
`u t ≤ c + ∫ s in a..t, β s * w (u s)` for all `t ∈ [a, b]`, then for every `t ∈ [a, b]`:
1. `ODE.bihariPrimitive w r₀ (c + ∫ s in a..t, β s * w (u s)) ≤
    ODE.bihariPrimitive w r₀ c + ∫ s in a..t, β s`; and
2. if `(ODE.bihariPrimitive w r₀ c + ∫ s in a..t, β s : EReal) < ODE.bihariUpperLimit w r₀`, then
   `u t ≤ ODE.bihariInverse w r₀ (ODE.bihariPrimitive w r₀ c + ∫ s in a..t, β s)`. -/
theorem bihari_osgood_integral {u β w : ℝ → ℝ} {a b c r₀ : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ_int : IntervalIntegrable β volume a b)
    (hβ0 : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hw_cont : ContinuousOn w (Ioi 0))
    (hw_mono : MonotoneOn w (Ici 0))
    (hw_zero : 0 ≤ w 0)
    (hw_pos : ∀ r > 0, 0 < w r)
    (hβw_int : IntervalIntegrable (fun s ↦ β s * w (u s)) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * w (u s)) :
    ∀ t ∈ Icc a b,
      ODE.bihariPrimitive w r₀ (c + ∫ s in a..t, β s * w (u s)) ≤
        ODE.bihariPrimitive w r₀ c + ∫ s in a..t, β s ∧
      (((ODE.bihariPrimitive w r₀ c + ∫ s in a..t, β s : ℝ) : EReal) <
        ODE.bihariUpperLimit w r₀ →
        u t ≤ ODE.bihariInverse w r₀ (ODE.bihariPrimitive w r₀ c + ∫ s in a..t, β s)) := by
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_of_mem_Icc hab ht
  have hβ_t : IntervalIntegrable β volume a t := hβ_int.mono_set hsub
  have hβw_t : IntervalIntegrable (fun s ↦ β s * w (u s)) volume a t := hβw_int.mono_set hsub
  -- Step 1: Set up `V ≥ c > 0` and verify AC-regularity of `G ∘ V` on `[a, t]`.
  let V : ℝ → ℝ := fun s ↦ c + ∫ r in a..s, β r * w (u r)
  have hw_nonneg : ∀ r ≥ 0, 0 ≤ w r := fun r hr ↦
    hw_zero.trans (hw_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr)
  have hV_ge : ∀ s ∈ Icc a t, c ≤ V s := fun s hs ↦
    le_add_of_nonneg_right <| intervalIntegral.integral_nonneg hs.1 fun r hr ↦
      mul_nonneg (hβ0 r ⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩)
        (hw_nonneg (u r) (hu0 r ⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩))
  have hV_pos : ∀ s ∈ uIcc a t, 0 < V s := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact hc.trans_le (hV_ge s hs)
  have hV_ac : AbsolutelyContinuousOnInterval V a t :=
    absolutelyContinuousOnInterval_const_add_integral hβw_t
  have hV_deriv : ∀ᵐ s, s ∈ uIoc a t → HasDerivAt V (β s * w (u s)) s :=
    ae_hasDerivAt_const_add_integral hβw_t
  let G : ℝ → ℝ := ODE.bihariPrimitive w r₀
  have hG_cd : ∀ x ∈ V '' uIcc a t, ContDiffAt ℝ 1 G x := by
    rintro x ⟨s, hs, rfl⟩
    exact contDiffAt_one_bihariPrimitive hr₀ (hV_pos s hs) hw_cont hw_pos
  have hGV_ac : AbsolutelyContinuousOnInterval (G ∘ V) a t :=
    hV_ac.comp_of_contDiffAt hG_cd
  have hGV_deriv : ∀ᵐ s, s ∈ uIoc a t →
      HasDerivAt (G ∘ V) ((w (V s))⁻¹ * (β s * w (u s))) s := by
    filter_upwards [hV_deriv] with s hs hmem
    have hpos := hV_pos s (uIoc_subset_uIcc hmem)
    exact (ODE.hasDerivAt_bihariPrimitive hr₀ hpos hw_cont hw_pos).comp s (hs hmem)
  have hGV_int : IntervalIntegrable (fun s ↦ (w (V s))⁻¹ * (β s * w (u s))) volume a t :=
    hGV_ac.intervalIntegrable_of_ae_hasDerivAt hGV_deriv
  have hGV_ftc : ∫ s in a..t, (w (V s))⁻¹ * (β s * w (u s)) = (G ∘ V) t - (G ∘ V) a :=
    hGV_ac.integral_eq_sub_of_ae_hasDerivAt hGV_deriv
  -- Step 2: Compare `(G ∘ V)' ≤ β` via monotonicity of `w`, then apply AC-FTC.
  have hmono : ∫ s in a..t, (w (V s))⁻¹ * (β s * w (u s)) ≤ ∫ s in a..t, β s := by
    apply intervalIntegral.integral_mono_on ht.1 hGV_int hβ_t
    intro s hs
    have hsab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    have hVs_pos : 0 < V s := hV_pos s (by rwa [uIcc_of_le ht.1])
    have hw_le : w (u s) ≤ w (V s) :=
      hw_mono (Set.mem_Ici.mpr (hu0 s hsab)) (Set.mem_Ici.mpr hVs_pos.le) (hle s hsab)
    have hwVs_pos : 0 < w (V s) := hw_pos (V s) hVs_pos
    have hratio : (w (V s))⁻¹ * w (u s) ≤ 1 := by
      rw [inv_mul_le_iff₀ hwVs_pos, mul_one]
      exact hw_le
    calc (w (V s))⁻¹ * (β s * w (u s))
        = β s * ((w (V s))⁻¹ * w (u s)) := by ring
      _ ≤ β s * 1 := mul_le_mul_of_nonneg_left hratio (hβ0 s hsab)
      _ = β s := mul_one _
  have hVa : V a = c := by simp [V]
  have hprim : G (V t) ≤ G c + ∫ s in a..t, β s := by
    rw [hGV_ftc, Function.comp_apply, Function.comp_apply, hVa] at hmono
    linarith
  -- Step 3: Invert `G` whenever the right-hand side lies below `bihariUpperLimit w r₀`.
  refine ⟨hprim, ?_⟩
  intro hlt
  set z : ℝ := G c + ∫ s in a..t, β s
  rw [ODE.bihariUpperLimit_def] at hlt
  obtain ⟨y₁, hy₁_pos, hy₁_lt⟩ : ∃ y₁ : ℝ, 0 < y₁ ∧ z < G y₁ := by
    rw [lt_iSup_iff] at hlt
    obtain ⟨y₁, hy₁⟩ := hlt
    rw [lt_iSup_iff] at hy₁
    obtain ⟨hy₁_pos, hy₁_lt⟩ := hy₁
    exact ⟨y₁, hy₁_pos, EReal.coe_lt_coe_iff.mp hy₁_lt⟩
  have hS_mem : V t ∈ {y : ℝ | 0 < y ∧ G y ≤ z} :=
    ⟨hV_pos t right_mem_uIcc, hprim⟩
  have hS_bdd : BddAbove {y : ℝ | 0 < y ∧ G y ≤ z} := by
    refine ⟨y₁, ?_⟩
    rintro y ⟨hy_pos, hy_le⟩
    by_contra! hgt
    have hstrict := ODE.strictMonoOn_bihariPrimitive hr₀ hw_cont hw_pos hy₁_pos hy_pos hgt
    linarith
  have hVt_le : V t ≤ ODE.bihariInverse w r₀ z := by
    rw [ODE.bihariInverse_def]
    exact le_csSup hS_bdd hS_mem
  exact (hle t ht).trans hVt_le

/-- **`c = 0` vanishing theorem under an Osgood modulus.**
If `a ≤ b`, `u ≥ 0` on `[a, b]`, `β ≥ 0` is interval-integrable on `[a, b]`, `w` is an Osgood
modulus (`ODE.IsOsgoodModulus w`), `s ↦ β s * w (u s)` is interval-integrable on `[a, b]`, and
`u t ≤ ∫ s in a..t, β s * w (u s)` for all `t ∈ [a, b]`, then `u t = 0` for all `t ∈ [a, b]`. -/
theorem bihari_osgood_vanishing {u β w : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ_int : IntervalIntegrable β volume a b)
    (hβ0 : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hw : ODE.IsOsgoodModulus w)
    (hβw_int : IntervalIntegrable (fun s ↦ β s * w (u s)) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ≤ ∫ s in a..t, β s * w (u s)) :
    ∀ t ∈ Icc a b, u t = 0 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    have hle0 := hle t ht
    simp only [intervalIntegral.integral_same] at hle0
    exact le_antisymm hle0 (hu0 t ht)
  · intro t ht
    have hres := ODE.le_bihariInverse_of_le_add_integral hlt le_rfl one_pos
      hu0 hβ_int hβ0 hw hβw_int (fun s hs ↦ by simpa using hle s hs) t ht
    exact hres.1 rfl

/-- **Sublinear power-law Bihari inequality (`0 < p < 1`).**
For `a ≤ b`, `0 < p < 1`, `0 ≤ c`, `u ≥ 0` on `[a, b]`, and `β ≥ 0` interval-integrable on `[a, b]`
with `s ↦ β s * u s ^ p` interval-integrable on `[a, b]`, if
`u t ≤ c + ∫ s in a..t, β s * u s ^ p` for all `t ∈ [a, b]`, then
`u t ≤ (c ^ (1 - p) + (1 - p) * ∫ s in a..t, β s) ^ (1 / (1 - p))` for all `t ∈ [a, b]`. -/
theorem bihari_power_sublinear {u β : ℝ → ℝ} {a b c p : ℝ}
    (hab : a ≤ b) (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 ≤ c)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ_int : IntervalIntegrable β volume a b)
    (hβ0 : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hβu_int : IntervalIntegrable (fun s ↦ β s * u s ^ p) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * u s ^ p) :
    ∀ t ∈ Icc a b,
      u t ≤ (c ^ (1 - p) + (1 - p) * ∫ s in a..t, β s) ^ (1 / (1 - p)) :=
  perov_bernoulli_integral hab hp0.le hp1 hc hu0 hβ_int hβ0 hβu_int hle

private lemma bihariPrimitive_rpow {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    ODE.bihariPrimitive (fun x : ℝ ↦ x ^ p) 1 r = (1 - r ^ (1 - p)) / (p - 1) := by
  rw [ODE.bihariPrimitive_def]
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hF : ∀ x ∈ uIcc (1 : ℝ) r,
      HasDerivAt (fun σ : ℝ ↦ (1 - σ ^ (1 - p)) / (p - 1)) ((x ^ p)⁻¹) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (lt_min one_pos hr) hx.1
    have hd1 : HasDerivAt (fun σ : ℝ ↦ σ ^ (1 - p)) ((1 - p) * x ^ (-p)) x := by
      simpa [sub_eq_add_neg] using Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx_pos.ne')
    have hd2 : HasDerivAt (fun σ : ℝ ↦ (1 - σ ^ (1 - p)) / (p - 1))
        ((0 - (1 - p) * x ^ (-p)) / (p - 1)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hd1).div_const (p - 1)
    convert hd2 using 1
    rw [Real.rpow_neg hx_pos.le]
    field_simp [hp1]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x ^ p)⁻¹) volume 1 r := by
    apply ContinuousOn.intervalIntegrable
    refine (ContinuousOn.rpow_const continuousOn_id (fun x hx ↦ Or.inl ?_)).inv₀ ?_
    · exact (lt_of_lt_of_le (lt_min one_pos hr) hx.1).ne'
    · intro x hx
      exact (Real.rpow_pos_of_pos (lt_of_lt_of_le (lt_min one_pos hr) hx.1) p).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [Real.one_rpow]

/-- **Superlinear power-law Bihari inequality (`1 < p`).**
Let `a ≤ b`, `1 < p`, `0 < c`, `u ≥ 0` on `[a, b]`, and `β ≥ 0` interval-integrable on `[a, b]`
with `s ↦ β s * u s ^ p` interval-integrable on `[a, b]`. If
`u t ≤ c + ∫ s in a..t, β s * u s ^ p` for all `t ∈ [a, b]`, then at every `t ∈ [a, b]` satisfying
the blow-up threshold `(p - 1) * c ^ (p - 1) * ∫ s in a..t, β s < 1`, we have
`u t ≤ c * (1 - (p - 1) * c ^ (p - 1) * ∫ s in a..t, β s) ^ (-(1 / (p - 1)))`. -/
theorem bihari_power_superlinear {u β : ℝ → ℝ} {a b c p : ℝ}
    (hab : a ≤ b) (hp : 1 < p) (hc : 0 < c)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ_int : IntervalIntegrable β volume a b)
    (hβ0 : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hβu_int : IntervalIntegrable (fun s ↦ β s * u s ^ p) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * u s ^ p) :
    ∀ t ∈ Icc a b,
      (p - 1) * c ^ (p - 1) * ∫ s in a..t, β s < 1 →
        u t ≤ c * (1 - (p - 1) * c ^ (p - 1) * ∫ s in a..t, β s) ^ (-(1 / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_cont : ContinuousOn (fun r : ℝ ↦ r ^ p) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id (fun r hr ↦ Or.inl (Set.mem_Ioi.mp hr).ne')
  have hw_mono : MonotoneOn (fun r : ℝ ↦ r ^ p) (Ici 0) := fun x hx _y _hy hxy ↦
    Real.rpow_le_rpow hx hxy hp0.le
  have hw_zero : (0 : ℝ) ≤ (0 : ℝ) ^ p := by rw [Real.zero_rpow hp0.ne']
  have hw_pos : ∀ r : ℝ, 0 < r → 0 < r ^ p := fun r hr ↦ Real.rpow_pos_of_pos hr p
  have hbih := bihari_osgood_integral hab hc one_pos hu0 hβ_int hβ0
    hw_cont hw_mono hw_zero hw_pos hβu_int hle
  intro t ht hthr
  set V : ℝ := c + ∫ s in a..t, β s * u s ^ p
  have hV_pos : 0 < V := lt_of_lt_of_le hc <| le_add_of_nonneg_right <|
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (hβ0 s ⟨hs.1, hs.2.trans ht.2⟩)
        (Real.rpow_nonneg (hu0 s ⟨hs.1, hs.2.trans ht.2⟩) p)
  have hprim := (hbih t ht).1
  rw [bihariPrimitive_rpow hp hV_pos, bihariPrimitive_rpow hp hc] at hprim
  have h1 : 1 - V ^ (1 - p) ≤ 1 - c ^ (1 - p) + (p - 1) * ∫ s in a..t, β s := by
    have := mul_le_mul_of_nonneg_left hprim hp1.le
    rw [mul_div_cancel₀ _ hp1.ne', mul_add, mul_div_cancel₀ _ hp1.ne'] at this
    exact this
  have h2 : c ^ (1 - p) - (p - 1) * ∫ s in a..t, β s ≤ V ^ (1 - p) := by linarith
  have hcp_pos : 0 < c ^ (p - 1) := Real.rpow_pos_of_pos hc (p - 1)
  have h3 : 1 - (p - 1) * c ^ (p - 1) * ∫ s in a..t, β s ≤ (V / c) ^ (1 - p) := by
    have hmul := mul_le_mul_of_nonneg_left h2 hcp_pos.le
    have hcc : c ^ (p - 1) * c ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hc]; norm_num
    have hVc : c ^ (p - 1) * V ^ (1 - p) = (V / c) ^ (1 - p) := by
      rw [Real.div_rpow hV_pos.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le,
        neg_sub, mul_comm]
    rw [mul_sub, hcc, hVc] at hmul
    linarith
  set D : ℝ := 1 - (p - 1) * c ^ (p - 1) * ∫ s in a..t, β s
  have hD_pos : 0 < D := sub_pos.mpr hthr
  have hVc_pos : 0 < V / c := div_pos hV_pos hc
  have h4 : (V / c) ^ (p - 1) ≤ D⁻¹ := by
    have hneg : (V / c) ^ (1 - p) = ((V / c) ^ (p - 1))⁻¹ := by
      rw [← Real.rpow_neg hVc_pos.le, neg_sub]
    rw [hneg] at h3
    rwa [le_inv_comm₀ hD_pos (Real.rpow_pos_of_pos hVc_pos _)] at h3
  have h5 : V / c ≤ D ^ (-(1 / (p - 1))) := by
    calc V / c
        = ((V / c) ^ (p - 1)) ^ (1 / (p - 1)) := by
          rw [one_div, Real.rpow_rpow_inv hVc_pos.le hp1.ne']
      _ ≤ (D⁻¹) ^ (1 / (p - 1)) :=
          Real.rpow_le_rpow (Real.rpow_pos_of_pos hVc_pos _).le h4 (by positivity)
      _ = D ^ (-(1 / (p - 1))) := by
          rw [Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le]
  calc u t
      ≤ V := hle t ht
    _ = c * (V / c) := (mul_div_cancel₀ V hc.ne').symm
    _ ≤ c * D ^ (-(1 / (p - 1))) := mul_le_mul_of_nonneg_left h5 hc.le

/-- **Canonical logarithmic Osgood modulus.**
Defined as `0` for `r ≤ 0`, `r * Real.log (Real.exp 1 / r)` for `r ∈ (0, 1]`, and `r` for
`r > 1`. -/
@[expose] noncomputable def osgoodLogModulus (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r ≤ 1 then r * Real.log (Real.exp 1 / r) else r

/-- Definitional unfolding of `osgoodLogModulus`. -/
theorem osgoodLogModulus_def (r : ℝ) :
    osgoodLogModulus r =
      if r ≤ 0 then 0 else if r ≤ 1 then r * Real.log (Real.exp 1 / r) else r :=
  rfl

/-- `osgoodLogModulus` vanishes on `(-∞, 0]`. -/
@[simp]
theorem osgoodLogModulus_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    osgoodLogModulus r = 0 := by
  simp [osgoodLogModulus_def, hr]

/-- Value of `osgoodLogModulus` at `0`. -/
theorem osgoodLogModulus_zero : osgoodLogModulus 0 = 0 :=
  osgoodLogModulus_of_nonpos le_rfl

/-- Explicit formula for `osgoodLogModulus` on `(0, 1]`. -/
theorem osgoodLogModulus_of_mem_Ioc {r : ℝ} (hr : r ∈ Ioc 0 1) :
    osgoodLogModulus r = r * Real.log (Real.exp 1 / r) := by
  rw [osgoodLogModulus_def]
  split_ifs with h0 h1
  · linarith [hr.1]
  · rfl
  · exact absurd hr.2 h1

/-- `osgoodLogModulus` is the identity on `[1, ∞)`. -/
@[simp]
theorem osgoodLogModulus_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    osgoodLogModulus r = r := by
  rw [osgoodLogModulus_def]
  split_ifs with h0 h1
  · linarith
  · have hr1 : r = 1 := le_antisymm h1 hr
    subst hr1
    simp
  · rfl

/-- Value of `osgoodLogModulus` at `1`. -/
theorem osgoodLogModulus_one : osgoodLogModulus 1 = 1 :=
  osgoodLogModulus_of_one_le le_rfl

private lemma osgoodLogModulus_eq_sub_mul_log {r : ℝ} (hr : r ∈ Icc 0 1) :
    osgoodLogModulus r = r - r * Real.log r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · simp
  · rw [osgoodLogModulus_of_mem_Ioc ⟨hpos, hr.2⟩,
      Real.log_div (Real.exp_pos 1).ne' hpos.ne', Real.log_exp]
    ring

private lemma continuousOn_osgoodLogModulus_Icc : ContinuousOn osgoodLogModulus (Icc 0 1) :=
  (continuous_id.sub Real.continuous_mul_log).continuousOn.congr
    (fun _ hr ↦ osgoodLogModulus_eq_sub_mul_log hr)

private lemma intervalIntegrable_inv_osgoodLogModulus {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hcont : ContinuousOn osgoodLogModulus (Ici 0))
    (hpos : ∀ r > 0, 0 < osgoodLogModulus r) :
    IntervalIntegrable (fun r ↦ (osgoodLogModulus r)⁻¹) volume c d := by
  apply ContinuousOn.intervalIntegrable
  refine (hcont.mono fun x hx ↦ ?_).inv₀ fun x hx ↦ ?_
  · rw [uIcc_of_le hcd] at hx
    exact (hc.trans_le hx.1).le
  · rw [uIcc_of_le hcd] at hx
    exact (hpos x (hc.trans_le hx.1)).ne'

private lemma hasDerivAt_neg_log_one_sub_log {r : ℝ} (hr : r ∈ Ioc 0 1) :
    HasDerivAt (fun σ : ℝ ↦ -Real.log (1 - Real.log σ)) (osgoodLogModulus r)⁻¹ r := by
  have hlog_le : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
  have h1log : 0 < 1 - Real.log r := by linarith
  have hd1 : HasDerivAt (fun σ : ℝ ↦ 1 - Real.log σ) (-r⁻¹) r := by
    simpa using (Real.hasDerivAt_log hr.1.ne').const_sub (1 : ℝ)
  have hd2 : HasDerivAt (fun σ : ℝ ↦ -Real.log (1 - Real.log σ))
      (-((-r⁻¹) / (1 - Real.log r))) r := (hd1.log h1log.ne').neg
  convert hd2 using 1
  rw [osgoodLogModulus_eq_sub_mul_log ⟨hr.1.le, hr.2⟩]
  have hfac : r - r * Real.log r = r * (1 - Real.log r) := by ring
  rw [hfac]
  field_simp [hr.1.ne', h1log.ne']

private lemma integral_inv_osgoodLogModulus_Ioc {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Ioc 0 1) (hr₂ : r₂ ∈ Ioc 0 1) :
    ∫ σ in r₁..r₂, (osgoodLogModulus σ)⁻¹ =
      Real.log (1 - Real.log r₁) - Real.log (1 - Real.log r₂) := by
  have hF : ∀ x ∈ uIcc r₁ r₂,
      HasDerivAt (fun σ : ℝ ↦ -Real.log (1 - Real.log σ)) (osgoodLogModulus x)⁻¹ x := by
    intro x hx
    exact hasDerivAt_neg_log_one_sub_log
      ⟨lt_of_lt_of_le (lt_min hr₁.1 hr₂.1) hx.1, hx.2.trans (max_le hr₁.2 hr₂.2)⟩
  have hint : IntervalIntegrable (fun σ : ℝ ↦ (osgoodLogModulus σ)⁻¹) volume r₁ r₂ := by
    apply ContinuousOn.intervalIntegrable
    have hcont : ContinuousOn osgoodLogModulus (uIcc r₁ r₂) := by
      have hsub : uIcc r₁ r₂ ⊆ Icc 0 1 := fun x hx ↦
        ⟨(lt_of_lt_of_le (lt_min hr₁.1 hr₂.1) hx.1).le, hx.2.trans (max_le hr₁.2 hr₂.2)⟩
      exact continuousOn_osgoodLogModulus_Icc.mono hsub
    refine hcont.inv₀ fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_of_lt_of_le (lt_min hr₁.1 hr₂.1) hx.1
    have hx_le : x ≤ 1 := hx.2.trans (max_le hr₁.2 hr₂.2)
    rw [osgoodLogModulus_eq_sub_mul_log ⟨hx_pos.le, hx_le⟩]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx_le
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

/-- `osgoodLogModulus` is an Osgood modulus (`ODE.IsOsgoodModulus`). -/
theorem isOsgoodModulus_osgoodLogModulus : ODE.IsOsgoodModulus osgoodLogModulus := by
  rw [ODE.isOsgoodModulus_iff]
  -- Step 1: Continuity on `[0, ∞)` by gluing `[0, 1]` and `[1, ∞)`.
  have hcont_Icc : ContinuousOn osgoodLogModulus (Icc 0 1) := continuousOn_osgoodLogModulus_Icc
  have hcont_Ici1 : ContinuousOn osgoodLogModulus (Ici 1) :=
    continuousOn_id.congr (fun r hr ↦ osgoodLogModulus_of_one_le hr)
  have hcont : ContinuousOn osgoodLogModulus (Ici 0) := by
    have hunion : Ici (0 : ℝ) = Icc 0 1 ∪ Ici 1 := by
      ext r
      simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro hr
        by_cases h1 : r ≤ 1
        · exact Or.inl ⟨hr, h1⟩
        · exact Or.inr (le_of_not_ge h1)
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · linarith
    rw [hunion]
    exact hcont_Icc.union_of_isClosed hcont_Ici1 isClosed_Icc isClosed_Ici
  -- Step 2: Monotonicity on `[0, ∞)` and strict positivity on `(0, ∞)`.
  have hderiv_Ioo : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt osgoodLogModulus (-Real.log r) r := by
    intro r hr
    have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log r + r * r⁻¹) r :=
      (hasDerivAt_id r).mul (Real.hasDerivAt_log hr.1.ne')
    have hsub : HasDerivAt (fun x : ℝ ↦ x - x * Real.log x) (-Real.log r) r := by
      convert (hasDerivAt_id' r).fun_sub hmul using 1
      field_simp [hr.1.ne']
      ring
    have hev : osgoodLogModulus =ᶠ[𝓝 r] (fun x : ℝ ↦ x - x * Real.log x) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact osgoodLogModulus_eq_sub_mul_log ⟨hx.1.le, hx.2.le⟩
    exact hsub.congr_of_eventuallyEq hev
  have hmono_Icc : MonotoneOn osgoodLogModulus (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont_Icc
    · intro r hr
      rw [interior_Icc] at hr
      exact (hderiv_Ioo r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hderiv_Ioo r hr).deriv]
      exact neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have hmono : MonotoneOn osgoodLogModulus (Ici 0) := by
    intro x hx y hy hxy
    by_cases hx1 : x ≤ 1
    · by_cases hy1 : y ≤ 1
      · exact hmono_Icc ⟨hx, hx1⟩ ⟨hy, hy1⟩ hxy
      · have hy1' : 1 ≤ y := le_of_not_ge hy1
        exact (hmono_Icc ⟨hx, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1).trans
          (by rw [osgoodLogModulus_one, osgoodLogModulus_of_one_le hy1']; exact hy1')
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      have hy1' : 1 ≤ y := hx1'.trans hxy
      rw [osgoodLogModulus_of_one_le hx1', osgoodLogModulus_of_one_le hy1']
      exact hxy
  have hpos : ∀ r > 0, 0 < osgoodLogModulus r := by
    intro r hr
    by_cases hr1 : r ≤ 1
    · rw [osgoodLogModulus_eq_sub_mul_log ⟨hr.le, hr1⟩]
      have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
      nlinarith
    · rw [osgoodLogModulus_of_one_le (le_of_not_ge hr1)]
      exact hr
  -- Step 3: Osgood integral divergence as `ε → 0⁺`.
  refine ⟨hcont, hmono, osgoodLogModulus_zero, hpos, ?_⟩
  intro δ hδ
  set m : ℝ := min δ 1
  have hm_pos : 0 < m := lt_min hδ one_pos
  have hm_le1 : m ≤ 1 := min_le_right δ 1
  have hm_leδ : m ≤ δ := min_le_left δ 1
  have htail_int : IntervalIntegrable (fun r ↦ (osgoodLogModulus r)⁻¹) volume m δ :=
    intervalIntegrable_inv_osgoodLogModulus hm_pos hm_leδ hcont hpos
  have hlim_main : Tendsto
      (fun ε : ℝ ↦ Real.log (1 - Real.log ε) - Real.log (1 - Real.log m) +
        ∫ r in m..δ, (osgoodLogModulus r)⁻¹) (𝓝[>] 0) atTop := by
    have hlog_neg : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h1log : Tendsto (fun ε : ℝ ↦ 1 - Real.log ε) (𝓝[>] 0) atTop := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hlog_neg
    have hloglog : Tendsto (fun ε : ℝ ↦ Real.log (1 - Real.log ε)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp h1log
    exact (hloglog.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  refine hlim_main.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hm_pos] with ε hε
  have hε_int : IntervalIntegrable (fun r ↦ (osgoodLogModulus r)⁻¹) volume ε m :=
    intervalIntegrable_inv_osgoodLogModulus hε.1 hε.2.le hcont hpos
  rw [← intervalIntegral.integral_add_adjacent_intervals hε_int htail_int]
  rw [integral_inv_osgoodLogModulus_Ioc ⟨hε.1, hε.2.le.trans hm_le1⟩ ⟨hm_pos, hm_le1⟩]

/-- **Closed-form logarithmic Bihari--Osgood inequality.**
Let `a ≤ b`, `0 < c ≤ 1`, `u ≥ 0` on `[a, b]`, and `β ≥ 0` interval-integrable on `[a, b]` with
`s ↦ β s * osgoodLogModulus (u s)` interval-integrable on `[a, b]`. If
`u t ≤ c + ∫ s in a..t, β s * osgoodLogModulus (u s)` for all `t ∈ [a, b]`, then for every
`t ∈ [a, b]` with `∫ s in a..t, β s ≤ Real.log (1 - Real.log c)`,
`u t ≤ Real.exp (1 - (1 - Real.log c) * Real.exp (-∫ s in a..t, β s))`. -/
theorem bihari_osgood_log {u β : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ_int : IntervalIntegrable β volume a b)
    (hβ0 : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hβw_int : IntervalIntegrable (fun s ↦ β s * osgoodLogModulus (u s)) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ≤ c + ∫ s in a..t, β s * osgoodLogModulus (u s)) :
    ∀ t ∈ Icc a b,
      ∫ s in a..t, β s ≤ Real.log (1 - Real.log c) →
        u t ≤ Real.exp (1 - (1 - Real.log c) * Real.exp (-∫ s in a..t, β s)) := by
  obtain ⟨hw_cont, hw_mono, hw_zero, hw_pos, _⟩ :=
    ODE.isOsgoodModulus_iff.mp isOsgoodModulus_osgoodLogModulus
  have hbih := bihari_osgood_integral hab hc0 one_pos hu0 hβ_int hβ0
    (hw_cont.mono Ioi_subset_Ici_self) hw_mono hw_zero.ge hw_pos hβw_int hle
  intro t ht hbound
  -- Step 1: Bound `V ≤ 1` via `bihariPrimitive osgoodLogModulus 1 V ≤ 0`.
  set V : ℝ := c + ∫ s in a..t, β s * osgoodLogModulus (u s)
  have hw_nn : ∀ r ≥ 0, 0 ≤ osgoodLogModulus r := fun r hr ↦
    hw_zero.ge.trans (hw_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr)
  have hV_pos : 0 < V := lt_of_lt_of_le hc0 <| le_add_of_nonneg_right <|
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (hβ0 s ⟨hs.1, hs.2.trans ht.2⟩) (hw_nn (u s) (hu0 s ⟨hs.1, hs.2.trans ht.2⟩))
  have hGc : ODE.bihariPrimitive osgoodLogModulus 1 c = -Real.log (1 - Real.log c) := by
    rw [ODE.bihariPrimitive_def,
      integral_inv_osgoodLogModulus_Ioc ⟨one_pos, le_rfl⟩ ⟨hc0, hc1⟩]
    simp
  have hprim : ODE.bihariPrimitive osgoodLogModulus 1 V ≤
      -Real.log (1 - Real.log c) + ∫ s in a..t, β s := by
    simpa [V, hGc] using (hbih t ht).1
  have hGV_le0 : ODE.bihariPrimitive osgoodLogModulus 1 V ≤
      ODE.bihariPrimitive osgoodLogModulus 1 1 := by
    rw [ODE.bihariPrimitive_self]
    linarith
  have hV_le1 : V ≤ 1 := by
    by_contra! hgt
    have hstr := ODE.strictMonoOn_bihariPrimitive one_pos
      (hw_cont.mono Ioi_subset_Ici_self) hw_pos one_pos hV_pos hgt
    linarith
  -- Step 2: Evaluate `bihariPrimitive` on `(0, 1]` and exponentiate twice.
  have hGV : ODE.bihariPrimitive osgoodLogModulus 1 V = -Real.log (1 - Real.log V) := by
    rw [ODE.bihariPrimitive_def,
      integral_inv_osgoodLogModulus_Ioc ⟨one_pos, le_rfl⟩ ⟨hV_pos, hV_le1⟩]
    simp
  rw [hGV] at hprim
  have hlog_ineq : Real.log (1 - Real.log c) - ∫ s in a..t, β s ≤ Real.log (1 - Real.log V) := by
    linarith
  have h1c_pos : 0 < 1 - Real.log c := by linarith [Real.log_nonpos hc0.le hc1]
  have h1V_pos : 0 < 1 - Real.log V := by linarith [Real.log_nonpos hV_pos.le hV_le1]
  have hexp1 : (1 - Real.log c) * Real.exp (-∫ s in a..t, β s) ≤ 1 - Real.log V := by
    have h := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_sub, Real.exp_log h1c_pos, Real.exp_log h1V_pos,
      div_eq_mul_inv, ← Real.exp_neg] at h
    exact h
  have hlogV : Real.log V ≤ 1 - (1 - Real.log c) * Real.exp (-∫ s in a..t, β s) := by linarith
  have hV_le : V ≤ Real.exp (1 - (1 - Real.log c) * Real.exp (-∫ s in a..t, β s)) := by
    rw [← Real.exp_log hV_pos]
    exact Real.exp_le_exp.mpr hlogV
  exact (hle t ht).trans hV_le

/-- **`c = 0` vanishing corollary for `osgoodLogModulus`.**
If `a ≤ b`, `u ≥ 0` on `[a, b]`, `β ≥ 0` is interval-integrable on `[a, b]`,
`s ↦ β s * osgoodLogModulus (u s)` is interval-integrable on `[a, b]`, and
`u t ≤ ∫ s in a..t, β s * osgoodLogModulus (u s)` for all `t ∈ [a, b]`, then `u t = 0` on
`[a, b]`. -/
theorem bihari_osgood_log_vanishing {u β : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hu0 : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hβ_int : IntervalIntegrable β volume a b)
    (hβ0 : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hβw_int : IntervalIntegrable (fun s ↦ β s * osgoodLogModulus (u s)) volume a b)
    (hle : ∀ t ∈ Icc a b, u t ≤ ∫ s in a..t, β s * osgoodLogModulus (u s)) :
    ∀ t ∈ Icc a b, u t = 0 :=
  bihari_osgood_vanishing hab hu0 hβ_int hβ0 isOsgoodModulus_osgoodLogModulus hβw_int hle

/-! ### 6. Saturation and non-vacuity witnesses -/

/-- **Exact saturation of `gronwall_discrete_prod`.**
When the linear recurrence `u (k + 1) = (1 + a k) * u k + b k` holds with equality for all `k < n`,
the discrete Grönwall upper bound is attained with exact equality. -/
theorem gronwall_discrete_prod_saturation {u a b : ℕ → ℝ} {n : ℕ}
    (hu : ∀ k < n, u (k + 1) = (1 + a k) * u k + b k) :
    u n = u 0 * ∏ i ∈ Finset.range n, (1 + a i) +
      ∑ k ∈ Finset.range n, b k * ∏ i ∈ Finset.Ico (k + 1) n, (1 + a i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hih := ih (fun k hk ↦ hu k (hk.trans (Nat.lt_succ_self m)))
    rw [hu m (Nat.lt_succ_self m), hih, Finset.prod_range_succ, Finset.sum_range_succ,
      Finset.Ico_self, Finset.prod_empty, mul_one]
    have hsum : (1 + a m) *
        (∑ k ∈ Finset.range m, b k * ∏ i ∈ Finset.Ico (k + 1) m, (1 + a i)) =
        ∑ k ∈ Finset.range m, b k * ∏ i ∈ Finset.Ico (k + 1) (m + 1), (1 + a i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : k + 1 ≤ m := Finset.mem_range.mp hk
      rw [Finset.prod_Ico_succ_top hk1]
      ring
    rw [mul_add, hsum]
    ring

/-- **Exact saturation of `ou_iang_integral`.**
For any `a, b ∈ ℝ` and `0 ≤ c`, the affine trajectory `u t = c + (t - a)` with unit weight
`f _ = 1` satisfies all hypotheses of `ou_iang_integral` with exact equality in both the quadratic
integral relation and the Ou-Iang bound. -/
theorem ou_iang_integral_saturation {a b c : ℝ} (hc : 0 ≤ c) :
    let u : ℝ → ℝ := fun t ↦ c + (t - a)
    let f : ℝ → ℝ := fun _ ↦ 1
    (∀ t ∈ Icc a b, 0 ≤ u t) ∧
    IntervalIntegrable f volume a b ∧
    IntervalIntegrable (fun s ↦ f s * u s) volume a b ∧
    (∀ t ∈ Icc a b, u t ^ 2 = c ^ 2 + 2 * ∫ s in a..t, f s * u s) ∧
    (∀ t ∈ Icc a b, u t = c + ∫ s in a..t, f s) := by
  dsimp only
  refine ⟨fun t ht ↦ by linarith [ht.1], intervalIntegrable_const, ?_, ?_, ?_⟩
  · exact (continuous_const.mul
      (continuous_const.add (continuous_id.sub continuous_const))).intervalIntegrable a b
  · intro t _
    have hF : ∀ x ∈ uIcc a t,
        HasDerivAt (fun s : ℝ ↦ (c + (s - a)) ^ 2) (2 * (1 * (c + (x - a)))) x := by
      intro x _
      have hd : HasDerivAt (fun s : ℝ ↦ c + (s - a)) 1 x :=
        ((hasDerivAt_id x).sub_const a).const_add c
      have hsq := hd.pow 2
      convert hsq using 1
      ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ 2 * (1 * (c + (s - a)))) volume a t :=
      (continuous_const.mul (continuous_const.mul
        (continuous_const.add (continuous_id.sub continuous_const)))).intervalIntegrable a t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    rw [intervalIntegral.integral_const_mul] at hftc
    linarith
  · intro t _
    simp [intervalIntegral.integral_const]

/-- **Exact saturation of `bihari_osgood_log`.**
For `a ≤ b`, `0 < c ≤ 1`, and `b - a ≤ Real.log (1 - Real.log c)`, the trajectory
`u t = Real.exp (1 - (1 - Real.log c) * Real.exp (-(t - a)))` with weight `β _ = 1` satisfies all
hypotheses of `bihari_osgood_log` and achieves exact equality in both the nonlinear integral
equation and the logarithmic Bihari--Osgood upper bound. -/
theorem bihari_osgood_log_saturation {a b c : ℝ} (hab : a ≤ b) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hba : b - a ≤ Real.log (1 - Real.log c)) :
    let u : ℝ → ℝ := fun t ↦ Real.exp (1 - (1 - Real.log c) * Real.exp (-(t - a)))
    let β : ℝ → ℝ := fun _ ↦ 1
    (∀ t ∈ Icc a b, 0 ≤ u t) ∧
    IntervalIntegrable β volume a b ∧
    IntervalIntegrable (fun s ↦ β s * osgoodLogModulus (u s)) volume a b ∧
    (∀ t ∈ Icc a b, u t = c + ∫ s in a..t, β s * osgoodLogModulus (u s)) ∧
    (∀ t ∈ Icc a b,
      u t = Real.exp (1 - (1 - Real.log c) * Real.exp (-∫ s in a..t, β s))) := by
  dsimp only
  set u : ℝ → ℝ := fun t ↦ Real.exp (1 - (1 - Real.log c) * Real.exp (-(t - a)))
  have h1c_pos : 0 < 1 - Real.log c := by linarith [Real.log_nonpos hc0.le hc1]
  have hu_le1 : ∀ s ∈ Icc a b, u s ≤ 1 := by
    intro s hs
    have hsa : s - a ≤ Real.log (1 - Real.log c) := by linarith [hs.2]
    have hexp : Real.exp (s - a) ≤ 1 - Real.log c := by
      rw [← Real.exp_log h1c_pos]
      exact Real.exp_le_exp.mpr hsa
    have hmul : 1 ≤ (1 - Real.log c) * Real.exp (-(s - a)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact hexp
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hu_deriv : ∀ s ∈ Icc a b, HasDerivAt u (1 * osgoodLogModulus (u s)) s := by
    intro s hs
    have hpos : 0 < u s := Real.exp_pos _
    have hle1 : u s ≤ 1 := hu_le1 s hs
    have hd_exp : HasDerivAt (fun x : ℝ ↦ -(x - a)) (-1) s :=
      ((hasDerivAt_id s).sub_const a).fun_neg
    have hd_inner : HasDerivAt
        (fun x : ℝ ↦ 1 - (1 - Real.log c) * Real.exp (-(x - a)))
        ((1 - Real.log c) * Real.exp (-(s - a))) s := by
      have h1 := ((hd_exp.exp).const_mul (1 - Real.log c)).const_sub (1 : ℝ)
      convert h1 using 1
      ring
    have hd_u := hd_inner.exp
    convert hd_u using 1
    rw [one_mul, osgoodLogModulus_eq_sub_mul_log ⟨hpos.le, hle1⟩]
    dsimp only [u]
    rw [Real.log_exp]
    ring
  have hu_cont : Continuous u := by
    refine Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul ?_))
    exact Real.continuous_exp.comp (continuous_id.sub continuous_const).neg
  have hint_all : IntervalIntegrable (fun s ↦ 1 * osgoodLogModulus (u s)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul
      (continuousOn_osgoodLogModulus_Icc.comp hu_cont.continuousOn fun s hs ↦ ?_)
    rw [uIcc_of_le hab] at hs
    exact ⟨(Real.exp_pos _).le, hu_le1 s hs⟩
  refine ⟨fun t _ ↦ (Real.exp_pos _).le, intervalIntegrable_const, hint_all, ?_, ?_⟩
  · intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_of_mem_Icc hab ht
    have hF : ∀ s ∈ uIcc a t, HasDerivAt u (1 * osgoodLogModulus (u s)) s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      exact hu_deriv s ⟨hs.1, hs.2.trans ht.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint_all.mono_set hsub)
    have hua : u a = c := by
      dsimp only [u]
      simp [Real.exp_log hc0]
    linarith
  · intro t _
    simp [intervalIntegral.integral_const]

end PaperLib.Analysis.ODE.GronwallToolbox
