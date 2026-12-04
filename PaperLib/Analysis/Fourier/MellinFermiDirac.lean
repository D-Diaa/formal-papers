/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Mellin Transforms of Fermi--Dirac Kernels and Radial Mixtures

This module establishes the Mellin transform identities for the elementary Fermi--Dirac kernel
$t \mapsto (e^t + 1)^{-1}$, its radial scalings $t \mapsto 2R / (e^{2tR} + 1)$, and radial
mixture kernels
$$\Phi_\mu(t) = 2 \int_{\mathbb{R}} \frac{|x|}{e^{2 t |x|} + 1} \, d\mu(x)$$
associated to finite Borel measures $\mu$ on $\mathbb{R}$ with finite first moment. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.fermiDiracPairTerm`: the $k$-th odd-even paired exponential term
  $e^{-(2k+1)t} - e^{-(2k+2)t}$, converging as a geometric series to $(e^t + 1)^{-1}$ on
  $(0, \infty)$.
* `PaperLib.MeasureTheory.fermiDiracMixture`: the radial Fermi--Dirac mixture transform
  $\Phi_\mu(t) = 2 \int_{\mathbb{R}} |x| (e^{2t|x|} + 1)^{-1}\,d\mu(x)$ of a Borel measure
  $\mu$ on $\mathbb{R}$.
* `PaperLib.MeasureTheory.fermiDiracKernelFactor`: the universal Mellin kernel factor
  $K(s) = 2^{1 - s}\,\Gamma(s)\,\eta(s)$ on $\mathbb{C}$.

## Main results

* `PaperLib.MeasureTheory.fermiDiracPairTerm_nonneg`,
  `PaperLib.MeasureTheory.summable_fermiDiracPairTerm`,
  `PaperLib.MeasureTheory.hasSum_fermiDiracPairTerm`,
  `PaperLib.MeasureTheory.tsum_fermiDiracPairTerm`: nonnegativity and geometric series
  convergence of the odd-even paired exponential series.
* `PaperLib.MeasureTheory.mellinConvergent_one_div_exp_add_one`,
  `PaperLib.MeasureTheory.mellin_one_div_exp_add_one`,
  `PaperLib.MeasureTheory.hasMellin_one_div_exp_add_one`,
  `PaperLib.MeasureTheory.mellinConvergent_one_div_exp_mul_add_one`,
  `PaperLib.MeasureTheory.mellin_one_div_exp_mul_add_one`,
  `PaperLib.MeasureTheory.hasMellin_one_div_exp_mul_add_one`,
  `PaperLib.MeasureTheory.mellin_fermiDirac_r_div`,
  `PaperLib.MeasureTheory.mellin_two_mul_fermiDirac_r_div`,
  `PaperLib.MeasureTheory.mellin_two_mul_fermiDirac_r_div_of_nonneg`: scalar and radially scaled
  Fermi--Dirac Mellin identities $\mathcal{M}[(e^t + 1)^{-1}](s) = \Gamma(s)\,\eta(s)$ for
  $\mathrm{Re}(s) > 0$.
* `PaperLib.MeasureTheory.continuous_fermiDiracMixture`,
  `PaperLib.MeasureTheory.continuousOn_fermiDiracMixture`,
  `PaperLib.MeasureTheory.antitone_fermiDiracMixture`,
  `PaperLib.MeasureTheory.mellinConvergent_fermiDiracMixture`,
  `PaperLib.MeasureTheory.mellin_fermiDiracMixture`,
  `PaperLib.MeasureTheory.hasMellin_fermiDiracMixture`: regularity, monotonicity, strip
  convergence, and Fubini factorization
  $\mathcal{M}[\Phi_\mu](s) = 2^{1-s}\Gamma(s)\eta(s)\int |x|^{1-s}\,d\mu(x)$ on
  $0 < \mathrm{Re}(s) < 1$.
* `PaperLib.MeasureTheory.analyticOnNhd_fermiDiracKernelFactor`,
  `PaperLib.MeasureTheory.analyticOnNhd_mellin_fermiDiracMixture`,
  `PaperLib.MeasureTheory.fermiDiracKernelFactor_one_half_ne_zero`,
  `PaperLib.MeasureTheory.countable_zeros_fermiDiracKernelFactor_verticalLine`,
  `PaperLib.MeasureTheory.countable_zeros_mellin_fermiDiracMixture_verticalLine`: complex
  analyticity on the critical strip, nonvanishing at $s = 1/2$, and isolatedness/countability of
  zeros along every vertical line $\mathrm{Re}(s) = c \in (0, 1)$.
* `PaperLib.MeasureTheory.mellin_fermiDiracMixture_dirac_one`,
  `PaperLib.MeasureTheory.mellin_fermiDiracMixture_dirac_zero`,
  `PaperLib.MeasureTheory.exists_fermiDiracMixture_mellin_ne_zero_at_one_half`: concrete Dirac
  evaluations at $x = 1$ and $x = 0$ and probability-measure nonvanishing at $s = 1/2$.

## References

* [V. I. Bogachev, *Measure Theory*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol. I,
  Ch. 2–3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company,
  Ch. 8 and Ch. 10, ISBN 0-07-100276-6.
* [E. T. Whittaker and G. N. Watson, *A course of modern analysis*][WW21] (2021), Cambridge
  University Press, Ch. XII–XIII, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9,
  Zbl 1468.30001.

## Tags

Mellin transform, Fermi-Dirac kernel, Dirichlet eta, radial mixture, analyticity
-/

public section

namespace PaperLib.MeasureTheory

open Filter Set Asymptotics PaperLib.DirichletEta
open _root_.MeasureTheory
open scoped Topology

section PairSeries

/-- The `k`-th odd-even paired exponential term
`Real.exp (-((2 * k + 1 : ℝ) * t)) - Real.exp (-((2 * k + 2 : ℝ) * t))` in the geometric
expansion of `1 / (Real.exp t + 1)`. -/
noncomputable def fermiDiracPairTerm (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((2 * (k : ℝ) + 1) * t)) - Real.exp (-((2 * (k : ℝ) + 2) * t))

/-- Function-level unfolding of `PaperLib.MeasureTheory.fermiDiracPairTerm`. -/
theorem fermiDiracPairTerm_def :
    fermiDiracPairTerm = fun (t : ℝ) (k : ℕ) ↦
      Real.exp (-((2 * (k : ℝ) + 1) * t)) - Real.exp (-((2 * (k : ℝ) + 2) * t)) := by
  rfl

/-- Pointwise formula for `PaperLib.MeasureTheory.fermiDiracPairTerm`. -/
@[grind =]
theorem fermiDiracPairTerm_apply (t : ℝ) (k : ℕ) :
    fermiDiracPairTerm t k =
      Real.exp (-((2 * (k : ℝ) + 1) * t)) - Real.exp (-((2 * (k : ℝ) + 2) * t)) := by
  rfl

/-- At `t = 0`, every paired exponential term `fermiDiracPairTerm 0 k` vanishes. -/
@[simp]
theorem fermiDiracPairTerm_zero (k : ℕ) : fermiDiracPairTerm 0 k = 0 := by
  simp [fermiDiracPairTerm_apply]

/-- For each `k : ℕ`, `t ↦ fermiDiracPairTerm t k` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_fermiDiracPairTerm (k : ℕ) :
    Continuous (fun t : ℝ ↦ fermiDiracPairTerm t k) := by
  simp only [fermiDiracPairTerm_def]
  fun_prop

/-- For `0 ≤ t`, every paired exponential term `fermiDiracPairTerm t k` is nonnegative. -/
theorem fermiDiracPairTerm_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ fermiDiracPairTerm t k := by
  rw [fermiDiracPairTerm_apply, sub_nonneg, Real.exp_le_exp]
  nlinarith

private lemma fermiDiracPairTerm_eq_geom (t : ℝ) (k : ℕ) :
    fermiDiracPairTerm t k =
      (Real.exp (-2 * t)) ^ k * (Real.exp (-t) - Real.exp (-2 * t)) := by
  rw [fermiDiracPairTerm_apply, ← Real.exp_nat_mul]
  have h1 : Real.exp (-((2 * (k : ℝ) + 1) * t)) =
      Real.exp ((k : ℝ) * (-2 * t)) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-((2 * (k : ℝ) + 2) * t)) =
      Real.exp ((k : ℝ) * (-2 * t)) * Real.exp (-2 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, h2, mul_sub]

/-- For `t > 0`, the paired exponential series `fermiDiracPairTerm t` is summable. -/
theorem summable_fermiDiracPairTerm {t : ℝ} (ht : 0 < t) :
    Summable (fermiDiracPairTerm t) := by
  have hterm : fermiDiracPairTerm t =
      fun k : ℕ ↦ (Real.exp (-2 * t)) ^ k * (Real.exp (-t) - Real.exp (-2 * t)) :=
    funext (fermiDiracPairTerm_eq_geom t)
  rw [hterm]
  have hnonneg : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have hlt1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact (hasSum_geometric_of_lt_one hnonneg hlt1).summable.mul_right _

/-- For `t > 0`, `fermiDiracPairTerm t` sums to `1 / (Real.exp t + 1)`. -/
theorem hasSum_fermiDiracPairTerm {t : ℝ} (ht : 0 < t) :
    HasSum (fermiDiracPairTerm t) (1 / (Real.exp t + 1)) := by
  have hterm : fermiDiracPairTerm t =
      fun k : ℕ ↦ (Real.exp (-2 * t)) ^ k * (Real.exp (-t) - Real.exp (-2 * t)) :=
    funext (fermiDiracPairTerm_eq_geom t)
  rw [hterm]
  have hnonneg : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have hlt1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one hnonneg hlt1).mul_right
    (Real.exp (-t) - Real.exp (-2 * t))
  have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hne_sub : 1 - Real.exp (-t) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
  have hval : (1 - Real.exp (-2 * t))⁻¹ * (Real.exp (-t) - Real.exp (-2 * t)) =
      1 / (Real.exp t + 1) := by
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp2]
    have hfac1 : 1 - Real.exp (-t) * Real.exp (-t) =
        (1 - Real.exp (-t)) * (1 + Real.exp (-t)) := by ring
    have hfac2 : Real.exp (-t) - Real.exp (-t) * Real.exp (-t) =
        Real.exp (-t) * (1 - Real.exp (-t)) := by ring
    rw [hfac1, hfac2]
    have hpos_exp : Real.exp t + 1 ≠ 0 := by positivity
    have hpos_add : 1 + Real.exp (-t) ≠ 0 := by positivity
    field_simp [hne_sub, hpos_exp, hpos_add]
    linear_combination hprod
  rwa [hval] at hgeom

/-- For `t > 0`, `∑' k, fermiDiracPairTerm t k = 1 / (Real.exp t + 1)`. -/
theorem tsum_fermiDiracPairTerm {t : ℝ} (ht : 0 < t) :
    ∑' k : ℕ, fermiDiracPairTerm t k = 1 / (Real.exp t + 1) :=
  (hasSum_fermiDiracPairTerm ht).tsum_eq

end PairSeries

section ScalarFermiDiracMellin

private lemma tsum_dirichletEtaPairTerm_eq_dirichletEta {s : ℂ} (hs : 0 < s.re) :
    (∑' k : ℕ, dirichletEtaPairTerm s k) = dirichletEta s := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [tsum_dirichletEtaPairTerm_one, dirichletEta_one]
  · rw [tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta hs hs1,
      dirichletEta_eq_of_ne_one hs1]

private lemma mellin_exp_neg_mul_pos {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) s =
      Complex.Gamma s * (1 / (c : ℂ) ^ s) := by
  have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hc
  have hlhs : mellin (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) s =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(c * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  rw [hlhs, hint]
  have hc_arg : (c : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hc.le]
    exact Real.pi_ne_zero.symm
  rw [one_div, Complex.inv_cpow _ _ hc_arg, ← one_div, mul_comm]

private lemma mellinConvergent_exp_neg_mul {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) s := by
  refine mellinConvergent_of_isBigO_rpow_exp (a := c) (b := 0) hc ?_ ?_ ?_ (by simpa using hs)
  · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  · refine IsBigO.of_bound 1 ?_
    filter_upwards with t
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact le_of_eq (congrArg Real.exp (by ring))
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
      Real.norm_of_nonneg zero_le_one, one_mul, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hc.le (le_of_lt ht))

private lemma integrable_fermiDiracPairTerm_cpow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (fermiDiracPairTerm t k : ℂ))
      (volume.restrict (Ioi 0)) := by
  have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have h1 := mellinConvergent_exp_neg_mul hk1 hs
  have h2 := mellinConvergent_exp_neg_mul hk2 hs
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [smul_eq_mul, smul_eq_mul, fermiDiracPairTerm_apply, Complex.ofReal_sub, mul_sub]

private lemma integral_fermiDiracPairTerm_cpow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * (fermiDiracPairTerm t k : ℂ) =
      Complex.Gamma s * dirichletEtaPairTerm s k := by
  have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have h1 := mellinConvergent_exp_neg_mul hk1 hs
  have h2 := mellinConvergent_exp_neg_mul hk2 hs
  have hsplit : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (fermiDiracPairTerm t k : ℂ)) =
      fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (Real.exp (-((2 * (k : ℝ) + 1) * t)) : ℂ) -
        (t : ℂ) ^ (s - 1) • (Real.exp (-((2 * (k : ℝ) + 2) * t)) : ℂ) := by
    ext t
    rw [smul_eq_mul, smul_eq_mul, fermiDiracPairTerm_apply, Complex.ofReal_sub, mul_sub]
  rw [hsplit, integral_sub h1 h2]
  change mellin (fun t : ℝ ↦ (Real.exp (-((2 * (k : ℝ) + 1) * t)) : ℂ)) s -
      mellin (fun t : ℝ ↦ (Real.exp (-((2 * (k : ℝ) + 2) * t)) : ℂ)) s = _
  rw [mellin_exp_neg_mul_pos hk1 hs, mellin_exp_neg_mul_pos hk2 hs]
  have hc1 : ((2 * (k : ℝ) + 1 : ℝ) : ℂ) = (2 * k + 1 : ℂ) := by push_cast; ring
  have hc2 : ((2 * (k : ℝ) + 2 : ℝ) : ℂ) = (2 * k + 2 : ℂ) := by push_cast; ring
  rw [hc1, hc2, dirichletEtaPairTerm_def]
  ring

private lemma setIntegral_norm_cpow_mul_ofReal_eq_re_mellin {g : ℝ → ℝ}
    (hg_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t) {s : ℂ}
    (hm : MellinConvergent (fun t : ℝ ↦ (g t : ℂ)) (s.re : ℂ)) :
    (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) * (g t : ℂ)‖) =
      (mellin (fun t : ℝ ↦ (g t : ℂ)) (s.re : ℂ)).re := by
  have hcongr : EqOn (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) * (g t : ℂ)‖)
      (fun t : ℝ ↦ ((t : ℂ) ^ ((s.re : ℂ) - 1) • (g t : ℂ)).re) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hsub : (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hpow : ((t : ℂ) ^ ((s.re : ℂ) - 1)).re = t ^ (s.re - 1) := by
      rw [hsub, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_re]
    dsimp only
    rw [smul_eq_mul, Complex.norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_of_nonneg (hg_nonneg t ht), Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hre_int := integral_re hm
  simp only [RCLike.re_to_complex] at hre_int
  exact hre_int

private lemma one_sub_ne_zero_of_re_lt_one {s : ℂ} (hs : s.re < 1) : 1 - s ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
  linarith

/-- For every `s : ℂ` with `0 < s.re`, the Fermi--Dirac kernel `t ↦ 1 / (Complex.exp t + 1)` is
Mellin convergent at `s`. -/
theorem mellinConvergent_one_div_exp_add_one {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ (1 : ℂ) / (Complex.exp t + 1)) s := by
  refine mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := 0) zero_lt_one ?_ ?_ ?_
    (by simpa using hs)
  · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    refine continuousOn_const.div ?_ fun t _ ↦ ?_
    · exact (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousOn.add
        continuousOn_const
    · rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_ne_zero]
      exact (by positivity : 0 < Real.exp t + 1).ne'
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = Real.exp (-t) * Real.exp t := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ Real.exp (-t) * (Real.exp t + 1) := by gcongr; linarith
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_zero, Real.rpow_zero,
      Real.norm_of_nonneg zero_le_one, one_mul, div_le_one (by positivity)]
    linarith [Real.one_le_exp (le_of_lt ht)]

/-- **Scalar Fermi--Dirac Mellin identity**: for every `s : ℂ` with `0 < s.re`,
`mellin (fun t : ℝ ↦ (1 : ℂ) / (Complex.exp t + 1)) s = Complex.Gamma s * dirichletEta s`. -/
theorem mellin_one_div_exp_add_one {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (1 : ℂ) / (Complex.exp t + 1)) s =
      Complex.Gamma s * dirichletEta s := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := fun k t ↦ (t : ℂ) ^ (s - 1) * (fermiDiracPairTerm t k : ℂ)
  -- Step 1: Verify termwise integrability and absolute summability of `∫ ‖F k‖` on `(0, ∞)`.
  have hF_int : ∀ k : ℕ, Integrable (F k) ν := integrable_fermiDiracPairTerm_cpow hs
  have hF_eq : ∀ k : ℕ, ∫ t, F k t ∂ν = Complex.Gamma s * dirichletEtaPairTerm s k :=
    integral_fermiDiracPairTerm_cpow hs
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂ν) := by
    have hsre : (0 : ℝ) < (s.re : ℂ).re := by simpa using hs
    have hnorm_eq : ∀ k : ℕ, ∫ t, ‖F k t‖ ∂ν =
        (Complex.Gamma (s.re : ℂ) * dirichletEtaPairTerm (s.re : ℂ) k).re := fun k ↦ by
      have hm_k : MellinConvergent (fun t : ℝ ↦ (fermiDiracPairTerm t k : ℂ)) (s.re : ℂ) :=
        (integrable_fermiDiracPairTerm_cpow hsre k).congr
          (.of_forall fun _ ↦ (smul_eq_mul _ _).symm)
      rw [setIntegral_norm_cpow_mul_ofReal_eq_re_mellin
        (fun _ ht ↦ fermiDiracPairTerm_nonneg ht.le k) hm_k]
      change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((s.re : ℂ) - 1) * (fermiDiracPairTerm t k : ℂ)).re = _
      rw [integral_fermiDiracPairTerm_cpow hsre k]
    simp_rw [hnorm_eq]
    refine Summable.of_norm_bounded
      ((summable_dirichletEtaPairTerm hsre).norm.mul_left ‖Complex.Gamma (s.re : ℂ)‖)
      fun k ↦ ?_
    calc ‖(Complex.Gamma (s.re : ℂ) * dirichletEtaPairTerm (s.re : ℂ) k).re‖
        ≤ ‖Complex.Gamma (s.re : ℂ) * dirichletEtaPairTerm (s.re : ℂ) k‖ :=
          Complex.abs_re_le_norm _
      _ = ‖Complex.Gamma (s.re : ℂ)‖ * ‖dirichletEtaPairTerm (s.re : ℂ) k‖ := norm_mul _ _
  -- Step 2: Interchange sum and integral via Fubini/dominated convergence.
  have hsum_int : HasSum (fun k : ℕ ↦ Complex.Gamma s * dirichletEtaPairTerm s k)
      (∫ t, ∑' k : ℕ, F k t ∂ν) := by
    simpa only [hF_eq] using hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have hsum_rhs : HasSum (fun k : ℕ ↦ Complex.Gamma s * dirichletEtaPairTerm s k)
      (Complex.Gamma s * dirichletEta s) := by
    rw [← tsum_dirichletEtaPairTerm_eq_dirichletEta hs]
    exact (summable_dirichletEtaPairTerm hs).hasSum.mul_left _
  -- Step 3: Identify the pointwise sum `∑' k, F k t` with `t ^ (s - 1) / (exp t + 1)`.
  have htsum_eq : ∫ t, ∑' k : ℕ, F k t ∂ν =
      mellin (fun t : ℝ ↦ (1 : ℂ) / (Complex.exp t + 1)) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hsumm : Summable (fun k : ℕ ↦ (fermiDiracPairTerm t k : ℂ)) :=
      Complex.ofRealCLM.summable (summable_fermiDiracPairTerm ht)
    dsimp only [F]
    rw [hsumm.tsum_mul_left, ← Complex.ofReal_tsum (fermiDiracPairTerm t),
      tsum_fermiDiracPairTerm ht, smul_eq_mul]
    push_cast
    rfl
  rw [← htsum_eq]
  exact hsum_int.unique hsum_rhs

/-- `HasMellin` form of `PaperLib.MeasureTheory.mellin_one_div_exp_add_one` for `0 < s.re`. -/
theorem hasMellin_one_div_exp_add_one {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ (1 : ℂ) / (Complex.exp t + 1)) s
      (Complex.Gamma s * dirichletEta s) :=
  ⟨mellinConvergent_one_div_exp_add_one hs, mellin_one_div_exp_add_one hs⟩

private lemma fermiDirac_r_div_eq_smul (R : ℝ) :
    (fun t : ℝ ↦ (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) =
      fun t : ℝ ↦ (R : ℂ) • ((fun u : ℝ ↦ (1 : ℂ) / (Complex.exp u + 1)) ((2 * R) * t)) := by
  ext t
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf

private lemma cpow_one_sub_eq_mul_cpow_neg {R : ℝ} (hR : 0 < R) (s : ℂ) :
    (R : ℂ) * ((2 * R : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (R : ℂ) ^ (1 - s) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zero_le_two hR.le (-s),
    Complex.ofReal_ofNat]
  have hR1 : (R : ℂ) * (R : ℂ) ^ (-s) = (R : ℂ) ^ (1 - s) := by
    nth_rw 1 [← Complex.cpow_one (R : ℂ)]
    rw [← Complex.cpow_add _ _ hR0, sub_eq_add_neg]
  calc (R : ℂ) * ((2 : ℂ) ^ (-s) * (R : ℂ) ^ (-s))
      = (2 : ℂ) ^ (-s) * ((R : ℂ) * (R : ℂ) ^ (-s)) := by ring
    _ = (2 : ℂ) ^ (-s) * (R : ℂ) ^ (1 - s) := by rw [hR1]

/-- For `0 < R` and `0 < s.re`, the scaled Fermi--Dirac kernel
`t ↦ (R : ℂ) / (Complex.exp (2 * t * R) + 1)` is Mellin convergent at `s`. -/
theorem mellinConvergent_fermiDirac_r_div {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) s := by
  have h2R : 0 < 2 * R := by positivity
  rw [fermiDirac_r_div_eq_smul R]
  exact ((MellinConvergent.comp_mul_left h2R).mpr
    (mellinConvergent_one_div_exp_add_one hs)).const_smul (R : ℂ)

/-- **Scaled Fermi--Dirac Mellin identity**: for `0 < R` and `0 < s.re`,
`mellin (fun t ↦ R / (Complex.exp (2 * t * R) + 1)) s` equals
`(2 : ℂ) ^ (-s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s)`. -/
theorem mellin_fermiDirac_r_div {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) s =
      (2 : ℂ) ^ (-s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s) := by
  have h2R : 0 < 2 * R := by positivity
  rw [fermiDirac_r_div_eq_smul R, mellin_const_smul,
    mellin_comp_mul_left (fun u : ℝ ↦ (1 : ℂ) / (Complex.exp u + 1)) s h2R,
    mellin_one_div_exp_add_one hs, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    cpow_one_sub_eq_mul_cpow_neg hR s]
  ring

/-- `HasMellin` form of `PaperLib.MeasureTheory.mellin_fermiDirac_r_div`. -/
theorem hasMellin_fermiDirac_r_div {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) s
      ((2 : ℂ) ^ (-s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s)) :=
  ⟨mellinConvergent_fermiDirac_r_div hR hs, mellin_fermiDirac_r_div hR hs⟩

/-- For `0 < R` and `0 < s.re`, the factor-`2` scaled Fermi--Dirac kernel
`t ↦ 2 * (R : ℂ) / (Complex.exp (2 * t * R) + 1)` is Mellin convergent at `s`. -/
theorem mellinConvergent_two_mul_fermiDirac_r_div {R : ℝ} (hR : 0 < R) {s : ℂ}
    (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ 2 * (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) s := by
  simpa only [mul_div_assoc, smul_eq_mul] using
    (mellinConvergent_fermiDirac_r_div hR hs).const_smul (2 : ℂ)

/-- **Scaled Fermi--Dirac Mellin identity with factor `2`**: for `0 < R` and `0 < s.re`,
`mellin (fun t ↦ 2 * R / (Complex.exp (2 * t * R) + 1)) s` equals
`(2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s)`. -/
theorem mellin_two_mul_fermiDirac_r_div {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ 2 * (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) s =
      (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s) := by
  have hfun : (fun t : ℝ ↦ 2 * (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) =
      fun t : ℝ ↦ (2 : ℂ) • ((R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) := by
    ext t
    simp only [smul_eq_mul, mul_div_assoc]
  have h2pow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    nth_rw 1 [← Complex.cpow_one (2 : ℂ)]
    rw [← Complex.cpow_add _ _ two_ne_zero, sub_eq_add_neg]
  rw [hfun, mellin_const_smul, mellin_fermiDirac_r_div hR hs, smul_eq_mul]
  calc (2 : ℂ) * ((2 : ℂ) ^ (-s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s))
      = ((2 : ℂ) * (2 : ℂ) ^ (-s)) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s) := by
        ring
    _ = (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s) := by
        rw [h2pow]

/-- `HasMellin` form of `PaperLib.MeasureTheory.mellin_two_mul_fermiDirac_r_div`. -/
theorem hasMellin_two_mul_fermiDirac_r_div {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ 2 * (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) s
      ((2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s)) :=
  ⟨mellinConvergent_two_mul_fermiDirac_r_div hR hs, mellin_two_mul_fermiDirac_r_div hR hs⟩

/-- Strip extension of `PaperLib.MeasureTheory.mellin_two_mul_fermiDirac_r_div` to `0 ≤ R` when
`0 < s.re` and `s.re < 1` (since `1 - s ≠ 0` forces `(0 : ℂ) ^ (1 - s) = 0`). -/
theorem mellin_two_mul_fermiDirac_r_div_of_nonneg {R : ℝ} (hR : 0 ≤ R) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun t : ℝ ↦ 2 * (R : ℂ) / (Complex.exp (2 * (t : ℂ) * R) + 1)) s =
      (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s * (R : ℂ) ^ (1 - s) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [mellin, Complex.zero_cpow (one_sub_ne_zero_of_re_lt_one hs1)]
  · exact mellin_two_mul_fermiDirac_r_div hRpos hs0

end ScalarFermiDiracMellin

section RadialMixture

/-- The radial Fermi--Dirac mixture transform of a Borel measure `μ` on `ℝ`, given by
`fermiDiracMixture μ t = 2 * ∫ x, |x| / (Real.exp (2 * t * |x|) + 1) ∂μ`. -/
noncomputable def fermiDiracMixture (μ : Measure ℝ) (t : ℝ) : ℝ :=
  2 * ∫ x : ℝ, |x| / (Real.exp (2 * t * |x|) + 1) ∂μ

/-- Function-level unfolding of `PaperLib.MeasureTheory.fermiDiracMixture`. -/
theorem fermiDiracMixture_def (μ : Measure ℝ) :
    fermiDiracMixture μ = fun t ↦ 2 * ∫ x : ℝ, |x| / (Real.exp (2 * t * |x|) + 1) ∂μ := by
  rfl

/-- Pointwise formula for `PaperLib.MeasureTheory.fermiDiracMixture`. -/
@[grind =]
theorem fermiDiracMixture_apply (μ : Measure ℝ) (t : ℝ) :
    fermiDiracMixture μ t = 2 * ∫ x : ℝ, |x| / (Real.exp (2 * t * |x|) + 1) ∂μ := by
  rfl

/-- The radial Fermi--Dirac mixture of the zero measure vanishes identically. -/
@[simp]
theorem fermiDiracMixture_zero_measure (t : ℝ) : fermiDiracMixture 0 t = 0 := by
  simp [fermiDiracMixture_apply]

/-- `fermiDiracMixture μ t` is nonnegative for every `μ` and `t`. -/
theorem fermiDiracMixture_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ fermiDiracMixture μ t := by
  rw [fermiDiracMixture_apply]
  exact mul_nonneg zero_le_two (integral_nonneg fun x ↦ div_nonneg (abs_nonneg x) (by positivity))

private lemma integrable_fermiDirac_integrand {μ : Measure ℝ}
    (hμ : Integrable (id : ℝ → ℝ) μ) {t : ℝ} :
    Integrable (fun x : ℝ ↦ |x| / (Real.exp (2 * t * |x|) + 1)) μ := by
  have hμ_abs : Integrable (fun x : ℝ ↦ |x|) μ := hμ.norm
  refine hμ_abs.mono ?_ ?_
  · exact (continuous_abs.div ((Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).add continuous_const)
      fun x ↦ (add_pos (Real.exp_pos _) zero_lt_one).ne').aestronglyMeasurable
  · filter_upwards with x
    have hden : 1 ≤ Real.exp (2 * t * |x|) + 1 := by linarith [Real.exp_pos (2 * t * |x|)]
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg x) (by positivity)),
      Real.norm_of_nonneg (abs_nonneg x)]
    exact div_le_self (abs_nonneg x) hden

private lemma fermiDirac_integrand_le_inv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |x| / (Real.exp (2 * t * |x|) + 1) ≤ 1 / (2 * t) := by
  have hexp : 2 * t * |x| + 1 ≤ Real.exp (2 * t * |x|) := Real.add_one_le_exp (2 * t * |x|)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma fermiDiracMixture_le_integral_abs {μ : Measure ℝ}
    (hμ : Integrable (id : ℝ → ℝ) μ) {t : ℝ} (ht : 0 ≤ t) :
    fermiDiracMixture μ t ≤ ∫ x : ℝ, |x| ∂μ := by
  have hμ_abs : Integrable (fun x : ℝ ↦ |x|) μ := hμ.norm
  rw [fermiDiracMixture_apply, ← integral_const_mul]
  refine integral_mono ((integrable_fermiDirac_integrand hμ).const_mul 2) hμ_abs fun x ↦ ?_
  have hden : 2 ≤ Real.exp (2 * t * |x|) + 1 := by
    linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * t * |x|)]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg x]

private lemma fermiDiracMixture_le_measure_div {μ : Measure ℝ} [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    fermiDiracMixture μ t ≤ μ.real Set.univ * t ^ (-1 : ℝ) := by
  rw [fermiDiracMixture_apply, Real.rpow_neg_one]
  by_cases hint : Integrable (fun x : ℝ ↦ |x| / (Real.exp (2 * t * |x|) + 1)) μ
  · calc 2 * ∫ x : ℝ, |x| / (Real.exp (2 * t * |x|) + 1) ∂μ
        ≤ 2 * ∫ _ : ℝ, (1 / (2 * t)) ∂μ :=
          mul_le_mul_of_nonneg_left
            (integral_mono hint (integrable_const _) (fermiDirac_integrand_le_inv ht)) zero_le_two
      _ = 2 * ((1 / (2 * t)) * μ.real Set.univ) := by
          rw [integral_const, smul_eq_mul]
          ring
      _ = μ.real Set.univ * t⁻¹ := by
          field_simp [ht.ne']
  · rw [integral_undef hint, mul_zero]
    positivity

/-- The radial Fermi--Dirac mixture `fermiDiracMixture μ` is continuous on `ℝ` whenever
`Integrable (id : ℝ → ℝ) μ`. -/
@[fun_prop]
theorem continuous_fermiDiracMixture {μ : Measure ℝ} (hμ : Integrable (id : ℝ → ℝ) μ) :
    Continuous (fermiDiracMixture μ) := by
  have hμ_abs : Integrable (fun x : ℝ ↦ |x|) μ := hμ.norm
  simp only [fermiDiracMixture_def]
  refine continuous_const.mul ?_
  refine continuous_of_dominated
    (bound := fun x : ℝ ↦ |x|)
    (fun t ↦ (integrable_fermiDirac_integrand hμ).aestronglyMeasurable)
    (fun t ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    hμ_abs ?_
  · rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg x) (by positivity))]
    have hden : 1 ≤ Real.exp (2 * t * |x|) + 1 := by linarith [Real.exp_pos (2 * t * |x|)]
    exact div_le_self (abs_nonneg x) hden
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact continuous_const.div ((Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).add continuous_const)
      fun t ↦ by positivity

/-- The radial Fermi--Dirac mixture `t ↦ (fermiDiracMixture μ t : ℂ)` is continuous on
`Set.Ici 0` (and in particular locally integrable on `Set.Ioi 0`). -/
@[fun_prop]
theorem continuousOn_fermiDiracMixture {μ : Measure ℝ} (hμ : Integrable (id : ℝ → ℝ) μ) :
    ContinuousOn (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) (Ici 0) :=
  (Complex.continuous_ofReal.comp (continuous_fermiDiracMixture hμ)).continuousOn

/-- The radial Fermi--Dirac mixture `fermiDiracMixture μ` is antitone on `ℝ` whenever
`Integrable (id : ℝ → ℝ) μ`. -/
theorem antitone_fermiDiracMixture {μ : Measure ℝ} (hμ : Integrable (id : ℝ → ℝ) μ) :
    Antitone (fermiDiracMixture μ) := by
  intro t₁ t₂ ht
  rw [fermiDiracMixture_apply, fermiDiracMixture_apply]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_fermiDirac_integrand hμ)
      (integrable_fermiDirac_integrand hμ) fun x ↦ ?_) zero_le_two
  refine div_le_div_of_nonneg_left (abs_nonneg x) (by positivity) ?_
  have hexp : 2 * t₁ * |x| ≤ 2 * t₂ * |x| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two) (abs_nonneg x)
  linarith [Real.exp_le_exp.mpr hexp]

private lemma fermiDiracMixture_isBigO_atTop {μ : Measure ℝ} [IsFiniteMeasure μ] :
    (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) =O[atTop] (· ^ (-1 : ℝ)) := by
  refine IsBigO.of_bound (μ.real Set.univ) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Complex.norm_real, Real.norm_of_nonneg (fermiDiracMixture_nonneg μ t),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact fermiDiracMixture_le_measure_div ht

private lemma fermiDiracMixture_isBigO_nhdsWithin_zero {μ : Measure ℝ}
    (hμ : Integrable (id : ℝ → ℝ) μ) :
    (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) =O[𝓝[>] 0] (· ^ (-0 : ℝ)) := by
  refine IsBigO.of_bound (∫ x : ℝ, |x| ∂μ) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Complex.norm_real, Real.norm_of_nonneg (fermiDiracMixture_nonneg μ t),
    neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
  exact fermiDiracMixture_le_integral_abs hμ (le_of_lt ht)

/-- For any finite Borel measure `μ` on `ℝ` with `Integrable (id : ℝ → ℝ) μ`, the Mellin
transform of `t ↦ (fermiDiracMixture μ t : ℂ)` converges throughout the open strip
`0 < s.re < 1`. -/
theorem mellinConvergent_fermiDiracMixture {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) s :=
  mellinConvergent_of_isBigO_rpow
    (((continuousOn_fermiDiracMixture hμ).mono Ioi_subset_Ici_self).locallyIntegrableOn
      measurableSet_Ioi)
    fermiDiracMixture_isBigO_atTop hs1 (fermiDiracMixture_isBigO_nhdsWithin_zero hμ)
    (by simpa using hs0)

private lemma integrable_abs_cpow_one_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (1 - s)) μ := by
  have hμ_abs : Integrable (fun x : ℝ ↦ |x|) μ := hμ.norm
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (1 - s)) μ :=
    ((Complex.continuous_ofReal.comp continuous_abs).aemeasurable.pow_const
      (1 - s)).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hμ_abs).mono hmeas ?_
  filter_upwards with x
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · dsimp only [Pi.add_apply]
    rw [← h0, Complex.ofReal_zero, Complex.zero_cpow (one_sub_ne_zero_of_re_lt_one hs1), norm_zero]
    exact norm_nonneg _
  · dsimp only [Pi.add_apply]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.one_re,
      Real.norm_of_nonneg (add_nonneg zero_le_one (abs_nonneg x))]
    rcases le_or_gt |x| 1 with hx1 | hx1
    · exact (Real.rpow_le_one (abs_nonneg x) hx1 (by linarith)).trans (by linarith [abs_nonneg x])
    · calc |x| ^ (1 - s.re) ≤ |x| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ = |x| := Real.rpow_one _
        _ ≤ 1 + |x| := le_add_of_nonneg_left zero_le_one

/-- **Fubini factorization for the radial Fermi--Dirac Mellin transform**: for every finite Borel
measure `μ` on `ℝ` with `Integrable (id : ℝ → ℝ) μ` and every `s : ℂ` with `0 < s.re < 1`,
`mellin (fun t ↦ (fermiDiracMixture μ t : ℂ)) s` equals
`(2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s * ∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (1 - s) ∂μ`. -/
theorem mellin_fermiDiracMixture {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) s =
      (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s *
        ∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (1 - s) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ (s - 1) *
      (2 * ((|p.2| : ℝ) : ℂ) / (Complex.exp (2 * (p.1 : ℂ) * ((|p.2| : ℝ) : ℂ)) + 1))
  -- Step 1: Establish joint measurability and Tonelli/Fubini product integrability of `Φ`.
  have hΦ_meas : Measurable Φ := by
    refine ((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _).mul ?_
    have hnum : Measurable (fun p : ℝ × ℝ ↦ 2 * ((|p.2| : ℝ) : ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.comp measurable_snd))
    have hden : Measurable (fun p : ℝ × ℝ ↦
        Complex.exp (2 * (p.1 : ℂ) * ((|p.2| : ℝ) : ℂ)) + 1) :=
      (Complex.continuous_exp.measurable.comp ((measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp
          (continuous_abs.measurable.comp measurable_snd)))).add measurable_const
    exact hnum.div hden
  have hΦ_int_prod : Integrable Φ (ν.prod μ) := by
    rw [integrable_prod_iff' hΦ_meas.aestronglyMeasurable]
    have hslice : ∀ x : ℝ, Integrable (fun t : ℝ ↦ Φ (t, x)) ν := fun x ↦ by
      rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hxpos
      · have hzero : (fun t : ℝ ↦ Φ (t, x)) = 0 := by
          ext t
          simp [Φ, ← hx0]
        rw [hzero]
        exact integrable_zero _ _ _
      · exact (mellinConvergent_two_mul_fermiDirac_r_div hxpos hs0).congr_fun
          (fun t _ ↦ by simp [Φ, smul_eq_mul]) measurableSet_Ioi
    refine ⟨Filter.Eventually.of_forall hslice, ?_⟩
    have hnorm_bound : ∀ x : ℝ, ∫ t : ℝ, ‖Φ (t, x)‖ ∂ν =
        ((2 : ℂ) ^ (1 - (s.re : ℂ)) * Complex.Gamma (s.re : ℂ) *
          dirichletEta (s.re : ℂ)).re * |x| ^ (1 - s.re) := fun x ↦ by
      rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hxpos
      · have hzero : (fun t : ℝ ↦ ‖Φ (t, x)‖) = 0 := by
          ext t
          simp [Φ, ← hx0]
        rw [hzero]
        change (∫ _ : ℝ, (0 : ℝ) ∂ν) = _
        rw [integral_zero, ← hx0, Real.zero_rpow (by linarith : 1 - s.re ≠ 0), mul_zero]
      · have hsre : (0 : ℝ) < (s.re : ℂ).re := by simpa using hs0
        let g : ℝ → ℝ := fun t ↦ 2 * |x| / (Real.exp (2 * t * |x|) + 1)
        have h_cast : ∀ t : ℝ, (g t : ℂ) =
            2 * ((|x| : ℝ) : ℂ) / (Complex.exp (2 * (t : ℂ) * ((|x| : ℝ) : ℂ)) + 1) :=
          fun t ↦ by
            have harg : (2 : ℂ) * (t : ℂ) * ((|x| : ℝ) : ℂ) = ((2 * t * |x| : ℝ) : ℂ) := by
              push_cast; rfl
            dsimp only [g]
            rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
              Complex.ofReal_exp, Complex.ofReal_one, harg]
        have hm_x : MellinConvergent (fun t : ℝ ↦ (g t : ℂ)) (s.re : ℂ) :=
          (mellinConvergent_two_mul_fermiDirac_r_div hxpos hsre).congr_fun
            (fun t _ ↦ by dsimp only; rw [h_cast t]) measurableSet_Ioi
        have hnorm_eq : ∫ t : ℝ, ‖Φ (t, x)‖ ∂ν =
            (mellin (fun t : ℝ ↦ (g t : ℂ)) (s.re : ℂ)).re := by
          calc ∫ t : ℝ, ‖Φ (t, x)‖ ∂ν
              = ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) * (g t : ℂ)‖ := by
                  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
                  dsimp only [Φ]
                  rw [h_cast t]
            _ = (mellin (fun t : ℝ ↦ (g t : ℂ)) (s.re : ℂ)).re :=
                  setIntegral_norm_cpow_mul_ofReal_eq_re_mellin
                    (fun _ _ ↦ by dsimp only [g]; positivity) hm_x
        have hm_val : mellin (fun t : ℝ ↦ (g t : ℂ)) (s.re : ℂ) =
            (2 : ℂ) ^ (1 - (s.re : ℂ)) * Complex.Gamma (s.re : ℂ) * dirichletEta (s.re : ℂ) *
              ((|x| : ℝ) : ℂ) ^ (1 - (s.re : ℂ)) := by
          have hfn : (fun t : ℝ ↦ (g t : ℂ)) = fun t : ℝ ↦
              2 * ((|x| : ℝ) : ℂ) / (Complex.exp (2 * (t : ℂ) * ((|x| : ℝ) : ℂ)) + 1) :=
            funext h_cast
          rw [hfn, mellin_two_mul_fermiDirac_r_div hxpos hsre]
        have hpow_real : ((|x| : ℝ) : ℂ) ^ (1 - (s.re : ℂ)) =
            ((|x| ^ (1 - s.re) : ℝ) : ℂ) := by
          have hsub : 1 - (s.re : ℂ) = ((1 - s.re : ℝ) : ℂ) := by push_cast; rfl
          rw [hsub, ← Complex.ofReal_cpow hxpos.le]
        rw [hnorm_eq, hm_val, hpow_real, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.ofReal_re]
    simp_rw [hnorm_bound]
    have habs_int : Integrable (fun x : ℝ ↦ |x| ^ (1 - s.re)) μ := by
      have hsub : (fun x : ℝ ↦ |x| ^ (1 - s.re)) =
          fun x : ℝ ↦ ‖((|x| : ℝ) : ℂ) ^ (1 - s)‖ := by
        ext x
        rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hxpos
        · rw [← hx0, Complex.ofReal_zero,
            Complex.zero_cpow (one_sub_ne_zero_of_re_lt_one hs1), norm_zero,
            Real.zero_rpow (by linarith)]
        · rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.sub_re, Complex.one_re]
      rw [hsub]
      exact (integrable_abs_cpow_one_sub hμ hs0 hs1).norm
    exact habs_int.const_mul _
  -- Step 2: Evaluate the `(t, x)` iterated integral as `mellin (fermiDiracMixture μ) s`.
  have hLHS : ∫ p : ℝ × ℝ, Φ p ∂(ν.prod μ) =
      mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) s := by
    rw [integral_prod _ hΦ_int_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hcongr_x : (fun x : ℝ ↦ Φ (t, x)) =
        fun x : ℝ ↦ (t : ℂ) ^ (s - 1) *
          ((2 * (|x| / (Real.exp (2 * t * |x|) + 1)) : ℝ) : ℂ) := by
      ext x
      simp only [Φ, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_ofNat]
      ring_nf
    have hpull : (∫ x : ℝ, ((2 * (|x| / (Real.exp (2 * t * |x|) + 1)) : ℝ) : ℂ) ∂μ) =
        ((fermiDiracMixture μ t : ℝ) : ℂ) := by
      have hr : (fun x : ℝ ↦ ((2 * (|x| / (Real.exp (2 * t * |x|) + 1)) : ℝ) : ℂ)) =
          fun x : ℝ ↦ (RCLike.ofReal (2 * (|x| / (Real.exp (2 * t * |x|) + 1))) : ℂ) := rfl
      rw [hr, integral_ofReal, fermiDiracMixture_apply, integral_const_mul]
      rfl
    rw [hcongr_x, integral_const_mul, hpull, smul_eq_mul]
  -- Step 3: Evaluate the swapped `(x, t)` iterated integral using the scalar Mellin identity.
  have hRHS : ∫ p : ℝ × ℝ, Φ p ∂(ν.prod μ) =
      (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s *
        ∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (1 - s) ∂μ := by
    rw [integral_prod_symm _ hΦ_int_prod]
    have hinner : (fun x : ℝ ↦ ∫ t : ℝ, Φ (t, x) ∂ν) =
        fun x : ℝ ↦ (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s *
          ((|x| : ℝ) : ℂ) ^ (1 - s) := by
      ext x
      exact mellin_two_mul_fermiDirac_r_div_of_nonneg (abs_nonneg x) hs0 hs1
    rw [hinner, integral_const_mul]
  exact hLHS.symm.trans hRHS

/-- `HasMellin` form of `PaperLib.MeasureTheory.mellin_fermiDiracMixture` on the strip
`0 < s.re < 1`. -/
theorem hasMellin_fermiDiracMixture {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) s
      ((2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s *
        ∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (1 - s) ∂μ) :=
  ⟨mellinConvergent_fermiDiracMixture hμ hs0 hs1, mellin_fermiDiracMixture hμ hs0 hs1⟩

end RadialMixture

section AnalyticityAndZeros

/-- The universal Fermi--Dirac Mellin factor
`fermiDiracKernelFactor s = (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s`. -/
noncomputable def fermiDiracKernelFactor (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s

/-- Function-level unfolding of `PaperLib.MeasureTheory.fermiDiracKernelFactor`. -/
theorem fermiDiracKernelFactor_def :
    fermiDiracKernelFactor = fun s ↦ (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s := by
  rfl

/-- Pointwise formula for `PaperLib.MeasureTheory.fermiDiracKernelFactor`. -/
@[grind =]
theorem fermiDiracKernelFactor_apply (s : ℂ) :
    fermiDiracKernelFactor s = (2 : ℂ) ^ (1 - s) * Complex.Gamma s * dirichletEta s := by
  rfl

/-- At `s = 1`, `fermiDiracKernelFactor 1 = Real.log 2`. -/
@[simp]
theorem fermiDiracKernelFactor_one : fermiDiracKernelFactor 1 = Real.log 2 := by
  rw [fermiDiracKernelFactor_apply, sub_self, Complex.cpow_zero, Complex.Gamma_one,
    dirichletEta_one, one_mul, one_mul]

/-- Schwarz reflection symmetry for `PaperLib.MeasureTheory.fermiDiracKernelFactor`. -/
@[simp]
theorem fermiDiracKernelFactor_conj (s : ℂ) :
    fermiDiracKernelFactor (starRingEnd ℂ s) = starRingEnd ℂ (fermiDiracKernelFactor s) := by
  have h2arg : (2 : ℂ).arg ≠ Real.pi := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg zero_le_two]
    exact Real.pi_ne_zero.symm
  have hpow : (2 : ℂ) ^ (1 - starRingEnd ℂ s) = starRingEnd ℂ ((2 : ℂ) ^ (1 - s)) := by
    have hsub : (1 : ℂ) - starRingEnd ℂ s = starRingEnd ℂ (1 - s) := by rw [map_sub, map_one]
    have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
    rw [hsub, Complex.cpow_conj _ _ h2arg, h2]
  rw [fermiDiracKernelFactor_apply, fermiDiracKernelFactor_apply, hpow, Complex.Gamma_conj,
    dirichletEta_conj, map_mul, map_mul]

/-- `fermiDiracKernelFactor` is complex analytic on the open right half-plane
`{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_fermiDiracKernelFactor :
    AnalyticOnNhd ℂ fermiDiracKernelFactor {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  change 0 < s.re at hs
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z)) s :=
    (differentiableAt_id.const_sub 1).const_cpow (.inl two_ne_zero)
  have hG : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m h ↦ ?_
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ((h2.mul hG).mul (differentiable_dirichletEta s)).differentiableWithinAt

/-- `fermiDiracKernelFactor` is complex analytic on the open critical strip
`Complex.HadamardThreeLines.verticalStrip 0 1`. -/
theorem analyticOnNhd_fermiDiracKernelFactor_verticalStrip :
    AnalyticOnNhd ℂ fermiDiracKernelFactor (Complex.HadamardThreeLines.verticalStrip 0 1) :=
  analyticOnNhd_fermiDiracKernelFactor.mono fun _ hs ↦ hs.1

/-- For every positive real number `σ > 0`, `fermiDiracKernelFactor σ ≠ 0`. -/
theorem fermiDiracKernelFactor_ofReal_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    fermiDiracKernelFactor σ ≠ 0 := by
  rw [fermiDiracKernelFactor_apply]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  · exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hσ)
  · intro h
    exact (dirichletEta_ofReal_re_pos hσ).ne' (by simp [h])

/-- At `s = 1 / 2`, `fermiDiracKernelFactor (1 / 2) ≠ 0`. -/
theorem fermiDiracKernelFactor_one_half_ne_zero :
    fermiDiracKernelFactor (1 / 2) ≠ 0 := by
  simpa using fermiDiracKernelFactor_ofReal_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)

/-- For any finite Borel measure `μ` on `ℝ` with `Integrable (id : ℝ → ℝ) μ`, the Mellin
transform `mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ))` is complex analytic on the open
critical strip `Complex.HadamardThreeLines.verticalStrip 0 1`. -/
theorem analyticOnNhd_mellin_fermiDiracMixture {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) :
    AnalyticOnNhd ℂ (mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)))
      (Complex.HadamardThreeLines.verticalStrip 0 1) :=
  analyticOnNhd_mellin_verticalStrip
    (((continuousOn_fermiDiracMixture hμ).mono Ioi_subset_Ici_self).locallyIntegrableOn
      measurableSet_Ioi)
    fermiDiracMixture_isBigO_atTop (fermiDiracMixture_isBigO_nhdsWithin_zero hμ)

private lemma countable_zeros_of_analyticOnNhd_ne_zero {f : ℂ → ℂ} {U : Set ℂ} {z₁ : ℂ}
    (hU_conn : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U)
    (hz₁ : z₁ ∈ U) (hfz₁ : f z₁ ≠ 0) :
    (∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0) ∧
      Set.Countable {z ∈ U | f z = 0} ∧
      ∀ c : ℝ, (∀ y : ℝ, (c : ℂ) + (y : ℂ) * Complex.I ∈ U) →
        Set.Countable {y : ℝ | f ((c : ℂ) + (y : ℂ) * Complex.I) = 0} := by
  have hiso : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := fun z₀ hz₀ ↦ by
    rcases (hf z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · have heq0 : EqOn f 0 U :=
        hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn hz₀
          ((hzero.filter_mono nhdsWithin_le_nhds).frequently)
      exact absurd (heq0 hz₁) hfz₁
    · exact hne
  have hcod : {z : ℂ | f z = 0}ᶜ ∈ codiscreteWithin U := by
    rw [mem_codiscreteWithin]
    intro z₀ hz₀
    rw [disjoint_principal_right]
    filter_upwards [hiso z₀ hz₀] with z hz hmem
    exact hz (by simpa using hmem.2)
  have hdisc : IsDiscrete {z ∈ U | f z = 0} := by
    have hd := isDiscrete_of_codiscreteWithin hcod
    exact hd.mono fun z hz ↦ ⟨hz.2, hz.1⟩
  have hcount : Set.Countable {z ∈ U | f z = 0} :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
  refine ⟨hiso, hcount, fun c hcU ↦ ?_⟩
  let g : ℝ → ℂ := fun y ↦ (c : ℂ) + (y : ℂ) * Complex.I
  have hinj : InjOn g (g ⁻¹' {z ∈ U | f z = 0}) := fun y₁ _ y₂ _ heq ↦ by
    have him := congrArg Complex.im heq
    simpa [g] using him
  refine Set.Countable.mono (fun y hy ↦ ?_) (hcount.preimage_of_injOn hinj)
  exact ⟨hcU y, hy⟩

private lemma countable_zeros_verticalStrip_of_one_half_ne_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Complex.HadamardThreeLines.verticalStrip 0 1))
    (hf_half : f (1 / 2) ≠ 0) :
    (∀ z₀ ∈ Complex.HadamardThreeLines.verticalStrip 0 1, ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0) ∧
      Set.Countable {z ∈ Complex.HadamardThreeLines.verticalStrip 0 1 | f z = 0} ∧
      ∀ {c : ℝ}, c ∈ Ioo 0 1 →
        Set.Countable {y : ℝ | f ((c : ℂ) + (y : ℂ) * Complex.I) = 0} := by
  have hconn : IsPreconnected (Complex.HadamardThreeLines.verticalStrip 0 1) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hhalf : (1 / 2 : ℂ) ∈ Complex.HadamardThreeLines.verticalStrip 0 1 := by
    change 0 < (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re < 1
    norm_num
  have hres := countable_zeros_of_analyticOnNhd_ne_zero hconn hf hhalf hf_half
  refine ⟨hres.1, hres.2.1, fun {c} hc ↦ hres.2.2 c fun y ↦ ?_⟩
  change 0 < ((c : ℂ) + (y : ℂ) * Complex.I).re ∧ ((c : ℂ) + (y : ℂ) * Complex.I).re < 1
  simpa using hc

/-- Every zero of `fermiDiracKernelFactor` in `{s : ℂ | 0 < s.re}` is isolated. -/
theorem eventually_ne_zero_nhdsNE_fermiDiracKernelFactor {s : ℂ} (hs : 0 < s.re) :
    ∀ᶠ z in 𝓝[≠] s, fermiDiracKernelFactor z ≠ 0 := by
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  exact (countable_zeros_of_analyticOnNhd_ne_zero hconn
    analyticOnNhd_fermiDiracKernelFactor (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
    fermiDiracKernelFactor_one_half_ne_zero).1 s hs

/-- The zero set of `fermiDiracKernelFactor` in the open critical strip
`Complex.HadamardThreeLines.verticalStrip 0 1` is countable. -/
theorem countable_zeros_fermiDiracKernelFactor_strip :
    Set.Countable {s ∈ Complex.HadamardThreeLines.verticalStrip 0 1 |
      fermiDiracKernelFactor s = 0} :=
  (countable_zeros_verticalStrip_of_one_half_ne_zero
    analyticOnNhd_fermiDiracKernelFactor_verticalStrip
    fermiDiracKernelFactor_one_half_ne_zero).2.1

/-- Along every vertical line `s.re = c` (`c ∈ Ioo 0 1`), `fermiDiracKernelFactor` vanishes at
only countably many points. -/
theorem countable_zeros_fermiDiracKernelFactor_verticalLine {c : ℝ} (hc : c ∈ Ioo 0 1) :
    Set.Countable {y : ℝ | fermiDiracKernelFactor ((c : ℂ) + (y : ℂ) * Complex.I) = 0} :=
  (countable_zeros_verticalStrip_of_one_half_ne_zero
    analyticOnNhd_fermiDiracKernelFactor_verticalStrip
    fermiDiracKernelFactor_one_half_ne_zero).2.2 hc

/-- If `μ` is a finite Borel measure on `ℝ` with `Integrable (id : ℝ → ℝ) μ` and `0 < ∫ x, |x| ∂μ`,
then `mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) (1 / 2) ≠ 0`. -/
theorem mellin_fermiDiracMixture_one_half_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hpos : 0 < ∫ x : ℝ, |x| ∂μ) :
    mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) (1 / 2) ≠ 0 := by
  have hs0 : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hs1 : (1 / 2 : ℂ).re < 1 := by norm_num
  rw [mellin_fermiDiracMixture hμ hs0 hs1]
  refine mul_ne_zero fermiDiracKernelFactor_one_half_ne_zero ?_
  have hsub_half : (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hint_real : (∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (1 - (1 / 2 : ℂ)) ∂μ) =
      ((∫ x : ℝ, |x| ^ (1 / 2 : ℝ) ∂μ : ℝ) : ℂ) := by
    have hfn : (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (1 - (1 / 2 : ℂ))) =
        fun x : ℝ ↦ (RCLike.ofReal (|x| ^ (1 / 2 : ℝ)) : ℂ) := by
      ext x
      change ((|x| : ℝ) : ℂ) ^ (1 - (1 / 2 : ℂ)) = ((|x| ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      rw [hsub_half, Complex.ofReal_cpow (abs_nonneg x)]
    rw [hfn, integral_ofReal]
    rfl
  rw [hint_real, Complex.ofReal_ne_zero]
  have hrpow_int : Integrable (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) μ := by
    have hcomp := (integrable_abs_cpow_one_sub hμ hs0 hs1).re
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (((|x| : ℝ) : ℂ) ^ (1 - (1 / 2 : ℂ))).re = |x| ^ (1 / 2 : ℝ)
    rw [hsub_half, ← Complex.ofReal_cpow (abs_nonneg x), Complex.ofReal_re]
  by_contra h0
  have hnonneg : 0 ≤ᵐ[μ] fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ) :=
    Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
  have hae0 : (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hrpow_int).mp h0
  have hae_abs0 : (fun x : ℝ ↦ |x|) =ᵐ[μ] 0 := by
    filter_upwards [hae0] with x hx
    change |x| = 0
    by_contra hne
    have hpos_x : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos_x (1 / 2 : ℝ)).ne' hx
  rw [integral_congr_ae hae_abs0] at hpos
  simp only [Pi.zero_apply, integral_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For a finite Borel measure `μ` with `Integrable (id : ℝ → ℝ) μ` and `0 < ∫ x, |x| ∂μ`, every
zero of `mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ))` in the open strip
`Complex.HadamardThreeLines.verticalStrip 0 1` is isolated. -/
theorem eventually_ne_zero_nhdsNE_mellin_fermiDiracMixture {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hpos : 0 < ∫ x : ℝ, |x| ∂μ)
    {s : ℂ} (hs : s ∈ Complex.HadamardThreeLines.verticalStrip 0 1) :
    ∀ᶠ z in 𝓝[≠] s, mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) z ≠ 0 :=
  (countable_zeros_verticalStrip_of_one_half_ne_zero
    (analyticOnNhd_mellin_fermiDiracMixture hμ)
    (mellin_fermiDiracMixture_one_half_ne_zero hμ hpos)).1 s hs

/-- For a finite Borel measure `μ` with `Integrable (id : ℝ → ℝ) μ` and `0 < ∫ x, |x| ∂μ`, the
zero set of `mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ))` in the open critical strip
`Complex.HadamardThreeLines.verticalStrip 0 1` is countable. -/
theorem countable_zeros_mellin_fermiDiracMixture_strip {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hpos : 0 < ∫ x : ℝ, |x| ∂μ) :
    Set.Countable {s ∈ Complex.HadamardThreeLines.verticalStrip 0 1 |
      mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) s = 0} :=
  (countable_zeros_verticalStrip_of_one_half_ne_zero
    (analyticOnNhd_mellin_fermiDiracMixture hμ)
    (mellin_fermiDiracMixture_one_half_ne_zero hμ hpos)).2.1

/-- For a finite Borel measure `μ` with `Integrable (id : ℝ → ℝ) μ` and `0 < ∫ x, |x| ∂μ`, along
every vertical line `s.re = c` (`c ∈ Ioo 0 1`),
`mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ))` vanishes at only countably many points. -/
theorem countable_zeros_mellin_fermiDiracMixture_verticalLine {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hpos : 0 < ∫ x : ℝ, |x| ∂μ)
    {c : ℝ} (hc : c ∈ Ioo 0 1) :
    Set.Countable {y : ℝ |
      mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) ((c : ℂ) + (y : ℂ) * Complex.I) = 0} :=
  (countable_zeros_verticalStrip_of_one_half_ne_zero
    (analyticOnNhd_mellin_fermiDiracMixture hμ)
    (mellin_fermiDiracMixture_one_half_ne_zero hμ hpos)).2.2 hc

end AnalyticityAndZeros

section Examples

/-- Evaluation of `fermiDiracMixture` at the unit point mass `Measure.dirac 1`. -/
theorem fermiDiracMixture_dirac_one (t : ℝ) :
    fermiDiracMixture (Measure.dirac 1) t = 2 / (Real.exp (2 * t) + 1) := by
  rw [fermiDiracMixture_apply, integral_dirac]
  simp [div_eq_mul_inv]

/-- Concrete witness (`Measure.dirac 1`): for `0 < s.re < 1`, the Mellin transform of
`fermiDiracMixture (Measure.dirac 1)` equals `fermiDiracKernelFactor s`. -/
theorem mellin_fermiDiracMixture_dirac_one {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun t : ℝ ↦ (fermiDiracMixture (Measure.dirac 1) t : ℂ)) s =
      fermiDiracKernelFactor s := by
  rw [mellin_fermiDiracMixture (integrable_dirac (by simp)) hs0 hs1, integral_dirac]
  simp [fermiDiracKernelFactor_apply]

/-- Concrete witness (`Measure.dirac 0`): `fermiDiracMixture (Measure.dirac 0)` vanishes
identically. -/
@[simp]
theorem fermiDiracMixture_dirac_zero (t : ℝ) :
    fermiDiracMixture (Measure.dirac 0) t = 0 := by
  rw [fermiDiracMixture_apply, integral_dirac]
  simp

/-- Concrete witness (`Measure.dirac 0`): the Mellin transform of
`fermiDiracMixture (Measure.dirac 0)` vanishes identically. -/
theorem mellin_fermiDiracMixture_dirac_zero (s : ℂ) :
    mellin (fun t : ℝ ↦ (fermiDiracMixture (Measure.dirac 0) t : ℂ)) s = 0 := by
  simp [mellin]

/-- Non-vanishing witness: there exists a probability measure `μ` on `ℝ` with finite first moment
whose Fermi--Dirac Mellin transform is nonzero at `s = 1 / 2`. -/
theorem exists_fermiDiracMixture_mellin_ne_zero_at_one_half :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable (id : ℝ → ℝ) μ ∧
      mellin (fun t : ℝ ↦ (fermiDiracMixture μ t : ℂ)) (1 / 2) ≠ 0 := by
  refine ⟨Measure.dirac 1, inferInstance, integrable_dirac (by simp), ?_⟩
  rw [mellin_fermiDiracMixture_dirac_one (by norm_num) (by norm_num)]
  exact fermiDiracKernelFactor_one_half_ne_zero

end Examples

end PaperLib.MeasureTheory
