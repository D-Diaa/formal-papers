/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import PaperLib.NumericalAnalysis.TimeIntegration.WeaklySingularGronwall
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Henry's Weakly Singular Fractional Grönwall Inequalities

This module develops continuous and discrete weakly singular (fractional) Grönwall inequalities
of order $\beta > 0$, following D. Henry (*Geometric Theory of Semilinear Parabolic Equations*,
Lecture Notes in Mathematics 840, Springer, 1981, Lemma 7.1.1) and the Dixon–McKee discrete
convolution theory, built on `Real.mittagLefflerOne`, `MeasureTheory.ae_fractional_gronwall_Ico`,
and `weakly_singular_discrete_gronwall_mono`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Henry's weakly singular Grönwall inequality**: almost-everywhere (`L¹_loc[0, T)`) and
   everywhere-pointwise (locally bounded `a`) resolvent-series bounds on `[0, T)` for
   `u t ≤ a t + b * ∫ s in 0..t, (t - s) ^ (β - 1) * u s`.
2. **Nondecreasing-forcing Mittag–Leffler bounds**: for nondecreasing nonnegative `a` (and in
   particular constant `a ≡ c ≥ 0`),
   `u t ≤ a t * Real.mittagLefflerOne β (b * Real.Gamma β * t ^ β)` for every `t ∈ [0, T)`.
3. **Exact Volterra identity and elementary exponential envelopes**: the Volterra integral equation
   `E_β(w t^β) = 1 + (w / Γ(β)) ∫_0^t (t - s)^(β - 1) E_β(w s^β) ds`, the parametric
   maximum-principle upper bound `E_β(w t^β) ≤ (c / (c - 1)) exp((c w)^(1/β) t)` for all `c > 1`,
   its `c = 2` specialization `2 exp((2 w)^(1/β) t)`, and the resulting elementary exponential
   Henry bound.
4. **Discrete weakly singular convolution Grönwall inequalities**: nondecreasing-forcing,
   constant-forcing, and shifted-index discrete bounds for `β ∈ (0, 1]`.
5. **Exact saturation and classical recovery**: exact Mittag–Leffler saturation for all `β > 0`,
   `b ≥ 0`, `c ≥ 0`, and recovery of the classical exponential Grönwall bound at `β = 1`.

## Main results

* `PaperLib.Analysis.ODE.henry_weaklySingular_gronwall`: almost-everywhere Henry resolvent bound on
  `[0, T)` for locally integrable nonnegative `a, u`.
* `PaperLib.Analysis.ODE.henry_weaklySingular_gronwall_pointwise`: everywhere-pointwise Henry
  resolvent bound on `[0, T)` for nonnegative `a` bounded above on each compact prefix `[0, t]`.
* `PaperLib.Analysis.ODE.henry_weaklySingular_nondec_mittagLeffler`: Mittag–Leffler bound
  `u t ≤ a t * E_β(b Γ(β) t^β)` for nondecreasing nonnegative `a`.
* `PaperLib.Analysis.ODE.henry_weaklySingular_const_mittagLeffler`: constant-forcing Mittag–Leffler
  bound.
* `PaperLib.Analysis.ODE.mittagLefflerOne_volterra_eq`: exact weakly singular Volterra identity for
  `Real.mittagLefflerOne β (w * t ^ β)`.
* `PaperLib.Analysis.ODE.mittagLefflerOne_le_mul_exp`: parametric exponential upper bound
  `E_β(w t^β) ≤ (c / (c - 1)) exp((c w)^(1/β) t)` for `c > 1`.
* `PaperLib.Analysis.ODE.mittagLefflerOne_le_two_mul_exp`: `c = 2` exponential upper bound for
  `Real.mittagLefflerOne`.
* `PaperLib.Analysis.ODE.henry_weaklySingular_nondec_exp`: elementary exponential Henry bound for
  nondecreasing nonnegative `a`.
* `PaperLib.Analysis.ODE.henry_discrete_weaklySingular`: discrete weakly singular Grönwall
  inequality with nondecreasing forcing for `β ∈ (0, 1]`.
* `PaperLib.Analysis.ODE.henry_discrete_weaklySingular_const`: constant-forcing discrete weakly
  singular Grönwall inequality.
* `PaperLib.Analysis.ODE.henry_discrete_weaklySingular_shifted`: shifted-index discrete weakly
  singular Grönwall inequality.
* `PaperLib.Analysis.ODE.henry_mittagLeffler_saturation`: exact Volterra and Mittag–Leffler equality
  theorem for all `β > 0`, `b ≥ 0`, `c ≥ 0`.
* `PaperLib.Analysis.ODE.henry_classical_beta_one`: recovery of exact exponential Grönwall at
  `β = 1`.

## References

* D. Henry, *Geometric Theory of Semilinear Parabolic Equations* (1981), Lecture Notes in
  Mathematics 840, Springer, Section 7.1, Lemma 7.1.1, doi:10.1007/bfb0089647.
* H. Ye, J. Gao, and Y. Ding, *A generalized Gronwall inequality and its application to a
  fractional differential equation* (2007), J. Math. Anal. Appl. 328(2), 1075–1081,
  doi:10.1016/j.jmaa.2006.05.061.
* [T. H. Gronwall, *Note on the derivatives with respect to a parameter of the solutions of a
  system of differential equations*][Gronwall_1919] (1919), Annals of Mathematics 20(4),
  292--296, doi:10.2307/1967124.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), 2nd ed.,
  Applied Mathematical Sciences 115, Springer, New York, ISBN 978-1-4419-7054-1,
  doi:10.1007/978-1-4419-7055-8, MR2744150.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  ISBN 0-07-100276-6.

## Tags

Gronwall inequality, Henry lemma, weakly singular integral inequality, Mittag-Leffler function,
Volterra integral equation
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib.Analysis.ODE

/-! ### 1. Henry's Weakly Singular Fractional Grönwall Inequalities -/

private lemma intervalIntegrable_sub_rpow {α t : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1)) volume 0 t := by
  have h0' := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
    (by linarith : -1 < α - 1)).comp_sub_left t
  simpa [sub_self, sub_zero] using h0'.symm

/-- **Henry's weakly singular Grönwall inequality (almost-everywhere form)**: for $\beta > 0$,
$b \ge 0$, and nonnegative locally integrable functions $a, u \in L^1_{\mathrm{loc}}[0, T)$
satisfying $u(t) \le a(t) + b \int_0^t (t - s)^{\beta - 1} u(s)\,ds$ for almost every
$t \in [0, T)$, one has
\[
  u(t) \le a(t) + \int_0^t \Bigl(\sum_{k=0}^\infty \frac{(b\,\Gamma(\beta))^{k+1}}
    {\Gamma((k+1)\beta)} (t - s)^{(k+1)\beta - 1}\Bigr) a(s)\,ds
\]
for almost every $t \in [0, T)$. -/
theorem henry_weaklySingular_gronwall {β T b : ℝ} {a u : ℝ → ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b)
    (ha_loc : LocallyIntegrableOn a (Ico 0 T) volume)
    (hu_loc : LocallyIntegrableOn u (Ico 0 T) volume)
    (ha_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] a)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] u)
    (hstep : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      u t ≤ a t + b * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) :
    ∀ᵐ t ∂volume.restrict (Ico 0 T),
      u t ≤ a t + ∫ s in (0 : ℝ)..t,
        (∑' k : ℕ, (b * Real.Gamma β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β) *
          (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1)) * a s := by
  have h := MeasureTheory.ae_fractional_gronwall_Ico (g := fun _ ↦ b) hβ ha_loc hu_loc
    ha_nn hu_nn (fun _ _ ↦ hb) monotoneOn_const hstep
  filter_upwards [h] with t ht
  simpa only [MeasureTheory.fractionalGronwallSeries_def,
    MeasureTheory.fractionalGronwallTerm_def] using ht

/-- **Henry's weakly singular Grönwall inequality (everywhere-pointwise form)**: for $\beta > 0$,
$b \ge 0$, and nonnegative functions $a, u$ on $[0, T)$ that are interval-integrable on $[0, t]$
for every $t \in [0, T)$, with $a$ bounded above on each compact prefix $[0, t]$, if
$u(t) \le a(t) + b \int_0^t (t - s)^{\beta - 1} u(s)\,ds$ holds at every $t \in [0, T)$, then the
resolvent-series estimate holds pointwise at every $t \in [0, T)$. -/
theorem henry_weaklySingular_gronwall_pointwise {β T b : ℝ} {a u : ℝ → ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b)
    (ha_nn : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ u t)
    (ha_int : ∀ t ∈ Ico 0 T, IntervalIntegrable a volume 0 t)
    (hu_int : ∀ t ∈ Ico 0 T, IntervalIntegrable u volume 0 t)
    (ha_bdd : ∀ t ∈ Ico 0 T, ∃ M, ∀ s ∈ Icc 0 t, a s ≤ M)
    (hstep : ∀ t ∈ Ico 0 T,
      u t ≤ a t + b * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) :
    ∀ t ∈ Ico 0 T,
      u t ≤ a t + ∫ s in (0 : ℝ)..t,
        (∑' k : ℕ, (b * Real.Gamma β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β) *
          (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1)) * a s := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have h0 : u 0 ≤ a 0 := by
    have h0_mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
    simpa using hstep 0 h0_mem
  have ha_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * β < 1 →
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * a s) volume 0 t := by
    intro k _
    set α : ℝ := ((k + 1 : ℕ) : ℝ) * β
    have hα : 0 < α := by positivity
    obtain ⟨M, hM⟩ := ha_bdd t ht
    set M' : ℝ := max M 0
    have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1)) volume 0 t :=
      intervalIntegrable_sub_rpow hα
    have hdom : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * M') (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hpow_int.mul_const M')
    have ha_on : IntegrableOn a (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (ha_int t ht)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine hdom.mono'
      ((((measurable_const.sub measurable_id).pow_const (α - 1)).aestronglyMeasurable).mul
        ha_on.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_cc : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
    have has_nn : 0 ≤ a s := ha_nn s (hsub hs_cc)
    have hpow_nn : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow_nn has_nn)]
    exact mul_le_mul_of_nonneg_left ((hM s hs_cc).trans (le_max_left M 0)) hpow_nn
  have hres := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable
    (g := fun _ ↦ b) (b := t) hβ
    (fun s hs ↦ ha_nn s (hsub (Ioc_subset_Icc_self hs)))
    (fun s hs ↦ hu_nn s (hsub (Ioc_subset_Icc_self hs)))
    (ha_int t ht) (hu_int t ht) (fun _ _ ↦ hb) monotoneOn_const h0
    (fun r hr ↦ hstep r (hsub (Ioc_subset_Icc_self hr))) ⟨ht.1, le_rfl⟩ ha_sing
  simpa only [MeasureTheory.fractionalGronwallSeries_def,
    MeasureTheory.fractionalGronwallTerm_def] using hres

/-! ### 2. Nondecreasing-Forcing Mittag–Leffler Bounds -/

/-- **Henry's weakly singular Grönwall inequality for nondecreasing forcing**: if $\beta > 0$,
$b \ge 0$, $a$ is nonnegative and nondecreasing on $[0, T)$, $u$ is nonnegative and locally
integrable on $[0, T)$, and $u(t) \le a(t) + b \int_0^t (t - s)^{\beta - 1} u(s)\,ds$ for all
$t \in [0, T)$, then
\[
  u(t) \le a(t)\,E_\beta\bigl(b\,\Gamma(\beta)\,t^\beta\bigr)
  \qquad \text{for every } t \in [0, T).
\] -/
theorem henry_weaklySingular_nondec_mittagLeffler {β T b : ℝ} {a u : ℝ → ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b)
    (ha_nn : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (ha_mono : MonotoneOn a (Ico 0 T))
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ u t)
    (hu_loc : LocallyIntegrableOn u (Ico 0 T) volume)
    (hstep : ∀ t ∈ Ico 0 T,
      u t ≤ a t + b * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) :
    ∀ t ∈ Ico 0 T,
      u t ≤ a t * Real.mittagLefflerOne β (b * Real.Gamma β * t ^ β) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have h0 := hstep 0 ht
    simpa [Real.zero_rpow hβ.ne', Real.mittagLefflerOne_zero] using h0
  · have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hu_int : IntervalIntegrable u volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mpr <|
        (hu_loc.integrableOn_compact_subset hsub isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hstep_const : ∀ r ∈ Ioc 0 t,
        u r ≤ a t * r ^ ((1 : ℝ) - 1) + b * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s := by
      intro r hr
      have hr_mem : r ∈ Ico 0 T := hsub (Ioc_subset_Icc_self hr)
      have har : a r ≤ a t := ha_mono hr_mem ht hr.2
      have hr1 : r ^ ((1 : ℝ) - 1) = 1 := by simp
      rw [hr1, mul_one]
      exact (hstep r hr_mem).trans (add_le_add har le_rfl)
    have hml := MeasureTheory.fractional_gronwall_rpow_mittagLeffler
      (β := β) (γ := 1) (b := t) (c := a t) (w := b) (g := fun _ ↦ b)
      hβ zero_lt_one (ha_nn t ht)
      (fun s hs ↦ hu_nn s (hsub (Ioc_subset_Icc_self hs)))
      hu_int (fun _ _ ↦ hb) monotoneOn_const hstep_const ⟨ht_pos, le_rfl⟩ le_rfl
    simpa [Real.Gamma_one, Real.mittagLefflerOne_def] using hml

/-- **Constant-forcing Henry weakly singular Grönwall inequality**: specialization of
`henry_weaklySingular_nondec_mittagLeffler` to constant forcing $a \equiv c \ge 0$. -/
theorem henry_weaklySingular_const_mittagLeffler {β T b c : ℝ} {u : ℝ → ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ u t)
    (hu_loc : LocallyIntegrableOn u (Ico 0 T) volume)
    (hstep : ∀ t ∈ Ico 0 T,
      u t ≤ c + b * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) :
    ∀ t ∈ Ico 0 T,
      u t ≤ c * Real.mittagLefflerOne β (b * Real.Gamma β * t ^ β) :=
  henry_weaklySingular_nondec_mittagLeffler (a := fun _ ↦ c) hβ hb
    (fun _ _ ↦ hc) monotoneOn_const hu_nn hu_loc hstep

/-! ### 3. Exact Volterra Identity and Elementary Exponential Upper Bounds -/

private lemma mul_rpow_pow_nat {w s β : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (w * s ^ β) ^ n = w ^ n * s ^ (β * (n : ℝ)) := by
  rw [mul_pow, ← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs]

private lemma lintegral_sub_rpow_mul_rpow {β α t : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α) (ht : 0 < t) :
    ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (β - 1) * s ^ α) =
      ENNReal.ofReal (Real.Gamma β * Real.Gamma (α + 1) / Real.Gamma (β + α + 1) *
        t ^ (β + α)) := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hcont : ContinuousOn (fun s : ℝ ↦ (s - 0) ^ α) (Icc 0 t) :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα
  have hrl_int : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) • (s - 0) ^ α)
      (Ioo 0 t) volume :=
    MeasureTheory.riemannLiouvilleIntegrable_iff.mp
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ hcont)
  have hint : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (β - 1) * s ^ α) (Ioo 0 t) volume := by
    refine IntegrableOn.congr_fun (hrl_int.const_mul (Real.Gamma β))
      (fun s _ ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul, sub_zero]
    field_simp [hGβ.ne']
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := β) (β := α) (a := 0) (x := t)
    hβ (by linarith) ht
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have hval : ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ α =
      Real.Gamma β * Real.Gamma (α + 1) / Real.Gamma (β + α + 1) * t ^ (β + α) := by
    have h1 : ∫ s in Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) • (s - 0) ^ α =
        (Real.Gamma β)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ α := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [smul_eq_mul, sub_zero]; ring
    rw [h1] at hrl
    have h2 : ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ α =
        Real.Gamma β * (Real.Gamma (α + 1) / Real.Gamma (β + α + 1) * (t - 0) ^ (β + α)) := by
      rw [← hrl, ← mul_assoc, mul_inv_cancel₀ hGβ.ne', one_mul]
    rw [h2, sub_zero]; ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun s : ℝ ↦ (t - s) ^ (β - 1) * s ^ α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _)
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint hnn, restrict_Ioo_eq_restrict_Ioc]

/-- **Exact weakly singular Volterra identity for the Mittag–Leffler function**: for all
$\beta > 0$, $w \ge 0$, and $t \ge 0$,
\[
  E_\beta(w t^\beta) = 1 + \frac{w}{\Gamma(\beta)} \int_0^t (t - s)^{\beta - 1}
    E_\beta(w s^\beta)\,ds.
\] -/
theorem mittagLefflerOne_volterra_eq {β w t : ℝ} (hβ : 0 < β) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    Real.mittagLefflerOne β (w * t ^ β) =
      1 + (w / Real.Gamma β) *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow hβ.ne', Real.mittagLefflerOne_zero]
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  let z : ℝ := w * t ^ β
  let term : ℕ → ℝ := fun n ↦
    Real.Gamma β * (w ^ n * t ^ (β * ((n + 1 : ℕ) : ℝ)) /
      Real.Gamma (β * ((n + 1 : ℕ) : ℝ) + 1))
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := fun n ↦ by
    dsimp only [term]
    exact mul_nonneg hGβ.le
      (div_nonneg (mul_nonneg (pow_nonneg hw n) (Real.rpow_nonneg ht _))
        (Real.Gamma_pos_of_pos (by positivity)).le)
  -- Step 1: establish summability of the integrated Mittag-Leffler series `term`.
  have hml_sum := (Real.hasSum_mittagLeffler hβ 1 z).summable
  have hterm_sum : Summable term := by
    rcases hw.eq_or_lt with rfl | hw_pos
    · have h0 : term = fun n ↦
          if n = 0 then Real.Gamma β * (t ^ β / Real.Gamma (β + 1)) else 0 := by
        ext n
        cases n with
        | zero => simp [term]
        | succ m => simp [term]
      rw [h0]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn]
    · have hscale : term = fun n ↦ (Real.Gamma β / w) *
          (z ^ (n + 1) / Real.Gamma (β * ((n + 1 : ℕ) : ℝ) + 1)) := by
        ext n
        dsimp only [term, z]
        rw [mul_rpow_pow_nat ht_pos.le (n + 1), pow_succ']
        field_simp [hw_pos.ne']
      rw [hscale]
      exact (hml_sum.comp_injective (add_left_injective 1)).mul_left _
  -- Step 2: compute each term's Lebesgue integral on `(0, t]` via Euler's Beta integral.
  have hterm_int : ∀ n : ℕ,
      ∫⁻ s in Ioc 0 t,
          ENNReal.ofReal ((t - s) ^ (β - 1) *
            ((w * s ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1))) =
        ENNReal.ofReal (term n) := by
    intro n
    have hGn : 0 < Real.Gamma (β * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hrew : ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal ((t - s) ^ (β - 1) *
          ((w * s ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1))) =
        ENNReal.ofReal (w ^ n / Real.Gamma (β * (n : ℝ) + 1)) *
          ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (β - 1) * s ^ (β * (n : ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [mul_rpow_pow_nat hs.1.le n,
        ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hw n) hGn.le)]
      congr 1; ring
    rw [hrew, lintegral_sub_rpow_mul_rpow hβ (by positivity) ht_pos,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hw n) hGn.le)]
    congr 1
    dsimp only [term]
    have harg : β + β * (n : ℝ) = β * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [harg]
    field_simp [hGn.ne']
  -- Step 3: apply Tonelli's theorem to identify the Bochner integral with `∑' n, term n`.
  have hlint : ∫⁻ s in Ioc 0 t,
      ENNReal.ofReal ((t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β)) =
      ENNReal.ofReal (∑' n : ℕ, term n) := by
    have h1 : ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal ((t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β)) =
        ∫⁻ s in Ioc 0 t, ∑' n : ℕ,
          ENNReal.ofReal ((t - s) ^ (β - 1) *
            ((w * s ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1))) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hts_nn : 0 ≤ (t - s) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      have hs_sum := Real.hasSum_mittagLeffler hβ 1 (w * s ^ β)
      have hsn_nn : ∀ n : ℕ, 0 ≤ (w * s ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1) := fun n ↦ by
        have hGn : 0 < Real.Gamma (β * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hws_nn : 0 ≤ w * s ^ β := mul_nonneg hw (Real.rpow_nonneg hs.1.le β)
        exact div_nonneg (pow_nonneg hws_nn n) hGn.le
      rw [Real.mittagLefflerOne_def, ← hs_sum.tsum_eq, ENNReal.ofReal_mul hts_nn,
        ENNReal.ofReal_tsum_of_nonneg hsn_nn hs_sum.summable, ← ENNReal.tsum_mul_left]
      congr 1 with n
      rw [← ENNReal.ofReal_mul hts_nn]
    have hm : ∀ n : ℕ, AEMeasurable
        (fun s : ℝ ↦ ENNReal.ofReal ((t - s) ^ (β - 1) *
          ((w * s ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1))))
        (volume.restrict (Ioc 0 t)) := fun n ↦
      ((((measurable_const.sub measurable_id).pow_const (β - 1)).mul
        (((measurable_const.mul (measurable_id.pow_const β)).pow_const n).div_const _)
        ).ennreal_ofReal).aemeasurable
    rw [h1, lintegral_tsum hm]
    simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_sum]
  have hcont_ml : Continuous fun s : ℝ ↦ Real.mittagLefflerOne β (w * s ^ β) :=
    (Real.contDiff_mittagLefflerOne hβ).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le))
  have hker_nn : ∀ s ∈ Ioc 0 t,
      0 ≤ (t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β) := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      (Real.mittagLefflerOne_pos hβ (mul_nonneg hw (Real.rpow_nonneg hs.1.le β))).le
  have hint : IntegrableOn
      (fun s : ℝ ↦ (t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β)) (Ioc 0 t) volume := by
    refine ⟨(((measurable_const.sub measurable_id).pow_const (β - 1)).aestronglyMeasurable).mul
      hcont_ml.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∫⁻ s in Ioc 0 t,
        ‖(t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β)‖ₑ =
        ∫⁻ s in Ioc 0 t,
          ENNReal.ofReal ((t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Real.eNorm_eq_ofReal (hker_nn s hs)
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  have hint_val : ∫ s in (0 : ℝ)..t,
      (t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β) = ∑' n : ℕ, term n := by
    rw [intervalIntegral.integral_of_le ht_pos.le]
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 t)]
        fun s : ℝ ↦ (t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hker_nn s hs
    have hof : ENNReal.ofReal (∫ s in Ioc 0 t,
        (t - s) ^ (β - 1) * Real.mittagLefflerOne β (w * s ^ β)) =
        ENNReal.ofReal (∑' n : ℕ, term n) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn_ae, hlint]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioc hker_nn) (tsum_nonneg hterm_nn)).mp hof
  -- Step 4: rescale by `w / Γ(β)` and recombine with the `n = 0` term `1`.
  rw [hint_val, ← tsum_mul_left]
  have hterm_mul : (fun n : ℕ ↦ (w / Real.Gamma β) * term n) =
      fun n : ℕ ↦ z ^ (n + 1) / Real.Gamma (β * ((n + 1 : ℕ) : ℝ) + 1) := by
    ext n
    dsimp only [term, z]
    rw [mul_rpow_pow_nat ht_pos.le (n + 1), pow_succ']
    field_simp [hGβ.ne']
  rw [hterm_mul, Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hβ 1 z).tsum_eq,
    hml_sum.tsum_eq_zero_add]
  simp [Real.Gamma_one]

/-- **Parametric elementary exponential upper bound for the Mittag–Leffler function**: for all
$\beta > 0$, $w \ge 0$, $t \ge 0$, and $c > 1$,
\[
  E_\beta(w t^\beta) \le \frac{c}{c - 1}\,\exp\bigl((c w)^{1 / \beta}\,t\bigr).
\] -/
theorem mittagLefflerOne_le_mul_exp {β w t c : ℝ}
    (hβ : 0 < β) (hw : 0 ≤ w) (ht : 0 ≤ t) (hc : 1 < c) :
    Real.mittagLefflerOne β (w * t ^ β) ≤
      (c / (c - 1)) * Real.exp ((c * w) ^ (1 / β) * t) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  rcases hw.eq_or_lt with rfl | hw_pos
  · have h1β : (1 / β : ℝ) ≠ 0 := one_div_ne_zero hβ.ne'
    simp only [zero_mul, mul_zero, Real.mittagLefflerOne_zero, Real.zero_rpow h1β,
      Real.exp_zero, mul_one]
    rw [one_le_div hc1]
    linarith
  -- Step 1: maximize the exponentially damped profile `φ(s) = exp(-γ s) E_β(w s^β)` on `[0, t]`.
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  set γ : ℝ := (c * w) ^ (1 / β)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (mul_pos hc0 hw_pos) (1 / β)
  have hγ_pow : γ ^ β = c * w := by
    dsimp only [γ]
    rw [← Real.rpow_mul (mul_pos hc0 hw_pos).le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-γ * s) * Real.mittagLefflerOne β (w * s ^ β)
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul <|
      (Real.contDiff_mittagLefflerOne hβ).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le))
  obtain ⟨t_star, ht_star_mem, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hφ_cont.continuousOn
  have hφ_star_nn : 0 ≤ φ t_star :=
    mul_nonneg (Real.exp_pos _).le
      (Real.mittagLefflerOne_pos hβ (mul_nonneg hw_pos.le (Real.rpow_nonneg ht_star_mem.1 β))).le
  -- Step 2: rewrite the Volterra identity at `t_star` in terms of `φ`.
  have hvol := mittagLefflerOne_volterra_eq hβ hw_pos.le ht_star_mem.1
  have hφ_eq : φ t_star = Real.exp (-γ * t_star) + (w / Real.Gamma β) *
      ∫ s in (0 : ℝ)..t_star,
        (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) * φ s := by
    have hmul := congrArg (fun x ↦ Real.exp (-γ * t_star) * x) hvol
    rw [mul_add, mul_one] at hmul
    change φ t_star = _ at hmul
    rw [hmul, ← mul_assoc, mul_comm (Real.exp (-γ * t_star)) (w / Real.Gamma β), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 2
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [φ]
    have hexp : Real.exp (-γ * t_star) =
        Real.exp (-γ * (t_star - s)) * Real.exp (-γ * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  -- Step 3: bound the damped Volterra kernel via `φ(s) ≤ φ(t_star)` and the Gamma integral.
  have hker_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-γ * (t_star - s))) (uIcc 0 t_star) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hint_ker : IntervalIntegrable
      (fun s : ℝ ↦ (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s))) volume 0 t_star :=
    (intervalIntegrable_sub_rpow hβ).mul_continuousOn hker_cont
  have hint_φ : IntervalIntegrable
      (fun s : ℝ ↦ (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) * φ s)
      volume 0 t_star :=
    hint_ker.mul_continuousOn hφ_cont.continuousOn
  have hint_le_max : ∫ s in (0 : ℝ)..t_star,
        (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) * φ s ≤
      φ t_star * ∫ s in (0 : ℝ)..t_star,
        (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) := by
    rw [mul_comm (φ t_star), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on ht_star_mem.1 hint_φ (hint_ker.mul_const _)
      fun s hs ↦ ?_
    have hker_nn : 0 ≤ (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) :=
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (hmax ⟨hs.1, hs.2.trans ht_star_mem.2⟩) hker_nn
  have hker_le : ∫ s in (0 : ℝ)..t_star,
      (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) ≤ Real.Gamma β / (c * w) := by
    have hchg : ∫ s in (0 : ℝ)..t_star,
        (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) =
        ∫ r in (0 : ℝ)..t_star, r ^ (β - 1) * Real.exp (-(γ * r)) := by
      simpa [sub_self, sub_zero, neg_mul] using
        (intervalIntegral.integral_comp_sub_left
          (fun r : ℝ ↦ r ^ (β - 1) * Real.exp (-(γ * r))) t_star (a := 0) (b := t_star))
    have hval_Ioi : ∫ r in Ioi (0 : ℝ), r ^ (β - 1) * Real.exp (-(γ * r)) =
        Real.Gamma β / (c * w) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hγ_pos, one_div, Real.inv_rpow hγ_pos.le,
        hγ_pow, inv_mul_eq_div]
    rw [hchg, intervalIntegral.integral_of_le ht_star_mem.1, ← hval_Ioi]
    refine setIntegral_mono_set (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hβ hγ_pos) ?_
      (ae_of_all _ fun _ hr ↦ hr.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  -- Step 4: absorb the `(1 / c) φ(t_star)` term and undo the exponential weight at `t`.
  have hexp_le_one : Real.exp (-γ * t_star) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [ht_star_mem.1]
  have hφ_star_le : φ t_star ≤ 1 + (1 / c) * φ t_star := by
    calc φ t_star
        = Real.exp (-γ * t_star) + (w / Real.Gamma β) *
            ∫ s in (0 : ℝ)..t_star,
              (t_star - s) ^ (β - 1) * Real.exp (-γ * (t_star - s)) * φ s := hφ_eq
      _ ≤ 1 + (w / Real.Gamma β) * (φ t_star * (Real.Gamma β / (c * w))) :=
          add_le_add hexp_le_one
            (mul_le_mul_of_nonneg_left
              (hint_le_max.trans (mul_le_mul_of_nonneg_left hker_le hφ_star_nn))
              (div_nonneg hw_pos.le hGβ.le))
      _ = 1 + (1 / c) * φ t_star := by
          congr 1; field_simp [hGβ.ne', hw_pos.ne', hc0.ne']
  have hφ_star_bound : φ t_star ≤ c / (c - 1) := by
    have hmul_c : c * φ t_star ≤ c + φ t_star := by
      have h1 := mul_le_mul_of_nonneg_left hφ_star_le hc0.le
      rw [mul_add, mul_one] at h1
      have hcancel : c * ((1 / c) * φ t_star) = φ t_star := by field_simp [hc0.ne']
      linarith
    rw [le_div_iff₀ hc1]
    linarith
  have hφ_t_le : φ t ≤ c / (c - 1) := (hmax ⟨ht, le_rfl⟩).trans hφ_star_bound
  have hmul_exp := mul_le_mul_of_nonneg_right hφ_t_le (Real.exp_pos (γ * t)).le
  have hcancel : φ t * Real.exp (γ * t) = Real.mittagLefflerOne β (w * t ^ β) := by
    dsimp only [φ]
    rw [mul_comm (Real.exp (-γ * t)), mul_assoc, ← Real.exp_add]
    simp
  rwa [hcancel] at hmul_exp

/-- **Canonical $c = 2$ exponential upper bound for the Mittag–Leffler function**: for all
$\beta > 0$, $w \ge 0$, and $t \ge 0$,
\[
  E_\beta(w t^\beta) \le 2\,\exp\bigl((2 w)^{1 / \beta}\,t\bigr).
\] -/
theorem mittagLefflerOne_le_two_mul_exp {β w t : ℝ} (hβ : 0 < β) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    Real.mittagLefflerOne β (w * t ^ β) ≤ 2 * Real.exp ((2 * w) ^ (1 / β) * t) := by
  have h := mittagLefflerOne_le_mul_exp hβ hw ht (by norm_num : (1 : ℝ) < 2)
  simpa [show (2 : ℝ) / (2 - 1) = 2 by norm_num] using h

/-- **Elementary exponential Henry Grönwall inequality for nondecreasing forcing**: under the
hypotheses of `henry_weaklySingular_nondec_mittagLeffler`, every $t \in [0, T)$ satisfies
\[
  u(t) \le 2\,a(t)\,\exp\bigl((2 b\,\Gamma(\beta))^{1 / \beta}\,t\bigr).
\] -/
theorem henry_weaklySingular_nondec_exp {β T b : ℝ} {a u : ℝ → ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b)
    (ha_nn : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (ha_mono : MonotoneOn a (Ico 0 T))
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ u t)
    (hu_loc : LocallyIntegrableOn u (Ico 0 T) volume)
    (hstep : ∀ t ∈ Ico 0 T,
      u t ≤ a t + b * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) :
    ∀ t ∈ Ico 0 T,
      u t ≤ 2 * a t * Real.exp ((2 * b * Real.Gamma β) ^ (1 / β) * t) := by
  intro t ht
  have hml := henry_weaklySingular_nondec_mittagLeffler hβ hb ha_nn ha_mono hu_nn hu_loc hstep t ht
  have hw : 0 ≤ b * Real.Gamma β := mul_nonneg hb (Real.Gamma_pos_of_pos hβ).le
  have hexp := mittagLefflerOne_le_two_mul_exp hβ hw ht.1
  calc u t ≤ a t * Real.mittagLefflerOne β (b * Real.Gamma β * t ^ β) := hml
    _ ≤ a t * (2 * Real.exp ((2 * (b * Real.Gamma β)) ^ (1 / β) * t)) :=
        mul_le_mul_of_nonneg_left hexp (ha_nn t ht)
    _ = 2 * a t * Real.exp ((2 * b * Real.Gamma β) ^ (1 / β) * t) := by ring_nf

/-! ### 4. Discrete Weakly Singular Convolution Grönwall Inequalities -/

/-- **Discrete weakly singular Grönwall inequality (Henry parameterization $\beta \in (0, 1]$)**:
if $\beta \in (0, 1]$, $\tau > 0$, $b \ge 0$, $a_0 \ge 0$, $a$ is nondecreasing on
$\{0, \dots, N\}$, and
\[
  u_n \le a_n + b \sum_{j = 0}^{n - 1} \tau\,((n - j)\tau)^{\beta - 1} u_j
  \qquad (0 \le n \le N),
\]
then $u_n \le 2\,a_n\,\exp\bigl((2 b\,\Gamma(\beta))^{1 / \beta}\,n\tau\bigr)$ for all
$n \le N$. -/
theorem henry_discrete_weaklySingular {u a : ℕ → ℝ} {b τ β : ℝ} {N : ℕ}
    (hβ : β ∈ Ioc 0 1) (hτ : 0 < τ) (hb : 0 ≤ b)
    (ha0 : 0 ≤ a 0) (ha_mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j)
    (hu : ∀ n ≤ N,
      u n ≤ a n + b * ∑ j ∈ Finset.range n,
        τ * (((n - j : ℕ) : ℝ) * τ) ^ (β - 1) * u j) :
    ∀ n ≤ N,
      u n ≤ 2 * a n * Real.exp ((2 * b * Real.Gamma β) ^ (1 / β) * ((n : ℝ) * τ)) := by
  have hβ'0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hβ'1 : 1 - β < 1 := sub_lt_self 1 hβ.1
  have hu' : ∀ n ≤ N,
      u n ≤ a n + b * ∑ j ∈ Finset.range n,
        τ * (((n - j : ℕ) : ℝ) * τ) ^ (-(1 - β)) * u j := by
    simpa [neg_sub] using hu
  have h := weakly_singular_discrete_gronwall_mono ha0 ha_mono hb hτ hβ'0 hβ'1 hu'
  simpa [sub_sub_cancel] using h

/-- **Constant-forcing discrete weakly singular Grönwall inequality**: specialization of
`henry_discrete_weaklySingular` to constant forcing $a \equiv A \ge 0$. -/
theorem henry_discrete_weaklySingular_const {u : ℕ → ℝ} {A b τ β : ℝ} {N : ℕ}
    (hβ : β ∈ Ioc 0 1) (hτ : 0 < τ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hu : ∀ n ≤ N,
      u n ≤ A + b * ∑ j ∈ Finset.range n,
        τ * (((n - j : ℕ) : ℝ) * τ) ^ (β - 1) * u j) :
    ∀ n ≤ N,
      u n ≤ 2 * A * Real.exp ((2 * b * Real.Gamma β) ^ (1 / β) * ((n : ℝ) * τ)) :=
  henry_discrete_weaklySingular (a := fun _ ↦ A) hβ hτ hb hA (fun _ _ _ _ ↦ le_rfl) hu

/-- **Shifted-index discrete weakly singular Grönwall inequality**: for $\beta \in (0, 1]$,
$\tau > 0$, $A, C_0, b \ge 0$, $u_0 \le A$, and
\[
  u_n \le A + C_0 \tau^\beta u_{n - 1} + b \sum_{j = 0}^{n - 2}
    \tau\,((n - 1 - j)\tau)^{\beta - 1} u_j \qquad (1 \le n \le N),
\]
every $n \le N$ satisfies
$u_n \le 2 A \exp\bigl((2 \max(C_0, 2^{1 - \beta} b)\,\Gamma(\beta))^{1 / \beta} n\tau\bigr)$. -/
theorem henry_discrete_weaklySingular_shifted {u : ℕ → ℝ} {A C₀ b τ β : ℝ} {N : ℕ}
    (hβ : β ∈ Ioc 0 1) (hτ : 0 < τ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hb : 0 ≤ b)
    (hu0 : u 0 ≤ A)
    (hu : ∀ n, 1 ≤ n → n ≤ N →
      u n ≤ A + C₀ * τ ^ β * u (n - 1) +
        b * ∑ j ∈ Finset.range (n - 1),
          τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (β - 1) * u j) :
    ∀ n ≤ N,
      u n ≤ 2 * A *
        Real.exp ((2 * max C₀ ((2 : ℝ) ^ (1 - β) * b) * Real.Gamma β) ^ (1 / β) *
          ((n : ℝ) * τ)) := by
  have hβ'0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hβ'1 : 1 - β < 1 := sub_lt_self 1 hβ.1
  have hu' : ∀ n, 1 ≤ n → n ≤ N →
      u n ≤ A + C₀ * τ ^ (1 - (1 - β)) * u (n - 1) +
        b * ∑ j ∈ Finset.range (n - 1),
          τ * (((n - 1 - j : ℕ) : ℝ) * τ) ^ (-(1 - β)) * u j := by
    simpa [sub_sub_cancel, neg_sub] using hu
  have h := weakly_singular_discrete_gronwall_shifted hA hC₀ hb hτ hβ'0 hβ'1 hu0 hu'
  simpa [sub_sub_cancel] using h

/-! ### 5. Exact Saturation and Classical Recovery -/

/-- **Exact Mittag–Leffler saturation of Henry's weakly singular Grönwall inequality**: for any
$\beta > 0$, $b \ge 0$, $c \ge 0$, and $T \in \mathbb{R}$, the function
$u(t) = c\,E_\beta(b\,\Gamma(\beta)\,t^\beta)$ is nonnegative and locally integrable on $[0, T)$,
solves the weakly singular Volterra equation $u(t) = c + b \int_0^t (t - s)^{\beta - 1} u(s)\,ds$
with exact equality on $[0, T)$, and attains equality in
`henry_weaklySingular_const_mittagLeffler`. -/
theorem henry_mittagLeffler_saturation {β b c T : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let u : ℝ → ℝ := fun t ↦ c * Real.mittagLefflerOne β (b * Real.Gamma β * t ^ β)
    (∀ t ∈ Ico 0 T, 0 ≤ u t) ∧
      LocallyIntegrableOn u (Ico 0 T) volume ∧
      (∀ t ∈ Ico 0 T,
        u t = c + b * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) ∧
      (∀ t ∈ Ico 0 T,
        u t = c * Real.mittagLefflerOne β (b * Real.Gamma β * t ^ β)) := by
  intro u
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hw : 0 ≤ b * Real.Gamma β := mul_nonneg hb hGβ.le
  refine ⟨?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · intro t ht
    exact mul_nonneg hc (Real.mittagLefflerOne_pos hβ (mul_nonneg hw (Real.rpow_nonneg ht.1 β))).le
  · have hcont : Continuous u :=
      continuous_const.mul <|
        (Real.contDiff_mittagLefflerOne hβ).continuous.comp
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le))
    exact hcont.locallyIntegrable.locallyIntegrableOn (Ico 0 T)
  · intro t ht
    have hvol := mittagLefflerOne_volterra_eq hβ hw ht.1
    have hmul := congrArg (fun x ↦ c * x) hvol
    have hpull : ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s =
        c * ∫ s in (0 : ℝ)..t,
          (t - s) ^ (β - 1) * Real.mittagLefflerOne β (b * Real.Gamma β * s ^ β) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [u]; ring
    rw [hpull]
    dsimp only [u]
    rw [hmul, mul_add, mul_one, mul_div_cancel_right₀ b hGβ.ne']
    ring

/-- **Classical $\beta = 1$ exponential Grönwall recovery**: setting $\beta = 1$ in
`henry_weaklySingular_const_mittagLeffler` recovers the exact exponential bound
$u(t) \le c\,\mathrm{e}^{b t}$ on $[0, T)$. -/
theorem henry_classical_beta_one {T b c : ℝ} {u : ℝ → ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ u t)
    (hu_loc : LocallyIntegrableOn u (Ico 0 T) volume)
    (hstep : ∀ t ∈ Ico 0 T, u t ≤ c + b * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Ico 0 T, u t ≤ c * Real.exp (b * t) := by
  have hstep1 : ∀ t ∈ Ico 0 T,
      u t ≤ c + b * ∫ s in (0 : ℝ)..t, (t - s) ^ ((1 : ℝ) - 1) * u s := by
    intro t ht
    simpa using hstep t ht
  have h := henry_weaklySingular_const_mittagLeffler zero_lt_one hb hc hu_nn hu_loc hstep1
  intro t ht
  simpa [Real.Gamma_one, Real.rpow_one, Real.mittagLefflerOne_one] using h t ht

example :
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let a : ℕ → ℝ := fun _ ↦ 1
    ((1 / 2 : ℝ) ∈ Ioc 0 1) ∧
      (∀ n ≤ 2,
        u n ≤ a n + 1 * ∑ j ∈ Finset.range n,
          (1 : ℝ) * (((n - j : ℕ) : ℝ) * 1) ^ ((1 / 2 : ℝ) - 1) * u j) ∧
      (∀ n ≤ 2,
        u n ≤ 2 * a n *
          Real.exp ((2 * 1 * Real.Gamma (1 / 2)) ^ (1 / (1 / 2 : ℝ)) * ((n : ℝ) * 1))) := by
  intro u a
  have hβ : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hu : ∀ n ≤ 2,
      u n ≤ a n + 1 * ∑ j ∈ Finset.range n,
        (1 : ℝ) * (((n - j : ℕ) : ℝ) * 1) ^ ((1 / 2 : ℝ) - 1) * u j := by
    intro n hn
    interval_cases n
    · simp [u, a]
    · simp [u, a]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, u, a]
      have hpos : 0 ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) := Real.rpow_nonneg (by norm_num) _
      norm_num
      linarith
  exact ⟨hβ, hu, henry_discrete_weaklySingular hβ zero_lt_one zero_le_one zero_le_one
    (fun _ _ _ _ ↦ le_rfl) hu⟩

end PaperLib.Analysis.ODE
