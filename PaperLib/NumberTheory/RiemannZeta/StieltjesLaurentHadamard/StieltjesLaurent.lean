module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import PaperLib.NumberTheory.LSeries.StieltjesConstants

import PaperLib.NumberTheory.Harmonic.StieltjesConstant
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stieltjes Constants, Laurent Expansion at $s = 1$, and Euler--Maclaurin Continuation

This file develops two classical aspects of `riemannZeta`:
1. Stieltjes constants $\gamma_n$, quantitative truncation bounds, Laurent expansion at $s = 1$,
   arbitrary-rate exponential decay, and the explicit Cauchy-integral estimate
   $|\gamma_n| / n! \le 4 \cdot 2^n$.
2. Special values at integers (Bernoulli evaluations and trivial zeros) and general order-$m$
   Euler--Maclaurin analytic continuation to $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1 - m\}$.

The Stieltjes constants `Real.stieltjesConstant`, discrepancy sequence
`Real.stieltjesDiscrepancy`, and Taylor expansion `Complex.hasSum_riemannZeta_add_one` are
imported from `PaperLib.NumberTheory.LSeries.StieltjesConstants`.

## Main declarations

* `NumberTheory.SelbergStieltjesApery.stieltjesConstant`:
  alias to the canonical `Real.stieltjesConstant`.
* `NumberTheory.SelbergStieltjesApery.stieltjesConstant_approx_bounds`:
  quantitative truncation bounds $0 \le D_n(N) - \gamma_n \le (\log N)^n / N$ for $N \ge e^n$.
* `NumberTheory.SelbergStieltjesApery.stieltjesConstant_zero_bounds` and
  `NumberTheory.SelbergStieltjesApery.stieltjesConstant_one_neg`:
  sign and range bounds $0 < \gamma_0 < 1$ and $\gamma_1 < 0$.
* `NumberTheory.SelbergStieltjesApery.zeta_laurentExpansion_at_one_stieltjes`,
  `NumberTheory.SelbergStieltjesApery.zeta_eq_pole_add_tsum_stieltjes`, and
  `NumberTheory.SelbergStieltjesApery.zeta_sub_pole_tendsto_stieltjesZero`:
  Laurent expansion of $\zeta(s)$ around $s = 1$ and regular-part limit.
* `NumberTheory.SelbergStieltjesApery.tendsto_stieltjesConstant_div_factorial_mul_pow`,
  `NumberTheory.SelbergStieltjesApery.stieltjesConstant_div_factorial_exp_decay`, and
  `NumberTheory.SelbergStieltjesApery.abs_stieltjesConstant_div_factorial_le`:
  super-exponential decay and explicit Cauchy bound $|\gamma_n| / n! \le 4 \cdot 2^n$.
* `NumberTheory.SelbergStieltjesApery.zeta_negativeInt_eq_bernoulli`,
  `NumberTheory.SelbergStieltjesApery.zeta_zero_eq_neg_half`,
  `NumberTheory.SelbergStieltjesApery.zeta_neg_one_eq`,
  `NumberTheory.SelbergStieltjesApery.zeta_neg_three_eq`,
  `NumberTheory.SelbergStieltjesApery.zeta_trivial_zeros`, and
  `NumberTheory.SelbergStieltjesApery.zeta_two_mul_nat_eq_bernoulli`:
  Bernoulli evaluations at non-positive and positive even integers and trivial zeros.
* `NumberTheory.SelbergStieltjesApery.zeta_eulerMaclaurin_order_one` and
  `NumberTheory.SelbergStieltjesApery.zeta_eulerMaclaurin_continuation`:
  order-$1$ and general order-$m$ Euler--Maclaurin analytic continuation of $\zeta(s)$.
-/

public section

namespace NumberTheory.SelbergStieltjesApery

open scoped BigOperators Topology ComplexOrder
open Filter MeasureTheory Set Asymptotics Complex

/-! ### Section 1: Stieltjes Constants, Laurent Expansion Around `s = 1`, and Decay Bounds -/

/-- The `n`-th Stieltjes constant $\gamma_n$, aliasing the canonical definition
`Real.stieltjesConstant`. -/
noncomputable abbrev stieltjesConstant (n : ℕ) : ℝ := Real.stieltjesConstant n

private lemma abs_fract_le_one (x : ℝ) : |Int.fract x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩

private lemma measurable_ofReal_fract : Measurable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp measurable_fract

private lemma norm_ofReal_fract_le_one (x : ℝ) : ‖((Int.fract x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_fract_le_one x

private lemma hasDerivAt_log_pow_div (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ n / t)
      (((n : ℝ) * (Real.log x) ^ (n - 1) - (Real.log x) ^ n) / x ^ 2) x := by
  cases n with
  | zero =>
    convert hasDerivAt_inv hx.ne' using 1
    · ext t; simp
    · simp only [Nat.cast_zero, zero_mul, pow_zero, zero_sub]; field_simp [hx.ne']
  | succ m =>
    convert ((Real.hasDerivAt_log hx.ne').fun_pow (m + 1)).fun_div (hasDerivAt_id' x) hx.ne'
      using 1
    simp only [Nat.add_sub_cancel]; push_cast; field_simp [hx.ne']

private lemma antitoneOn_log_pow_div (n : ℕ) :
    AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ n / t) (Set.Ici (Real.exp n)) := by
  cases n with
  | zero =>
    intro x hx _ _ hxy; simp only [pow_zero]
    exact one_div_le_one_div_of_le (by linarith [show (1 : ℝ) ≤ x by simpa using hx]) hxy
  | succ m =>
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (((Real.continuousOn_log.mono fun _ hx ↦ ((Real.exp_pos _).trans_le hx).ne').pow _).div
        continuousOn_id fun _ ht ↦ ((Real.exp_pos _).trans_le ht).ne')
      (fun t ht ↦ (hasDerivAt_log_pow_div (m + 1)
        ((Real.exp_pos _).trans (by simpa using ht))).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hlog := (Real.log_lt_log (Real.exp_pos _) ht).le; rw [Real.log_exp] at hlog
    push_cast at hlog; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact div_nonpos_of_nonpos_of_nonneg (by
      rw [pow_succ]; nlinarith [pow_nonneg
        (by linarith [show (0 : ℝ) ≤ m + 1 by positivity] : 0 ≤ Real.log t) m]) (sq_nonneg t)

private lemma intervalIntegral_log_pow_div (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, (Real.log t) ^ n / t) =
      ((Real.log b) ^ (n + 1) - (Real.log a) ^ (n + 1)) / (n + 1) := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hb) ht.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (Real.log t) ^ (n + 1) / (n + 1)) (f' := fun t : ℝ ↦ (Real.log t) ^ n / t)
    (fun t ht ↦ (((Real.hasDerivAt_log (hpos t ht).ne').fun_pow (n + 1)).div_const _).congr_deriv
      (by push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (hpos t ht).ne']))
    (ContinuousOn.intervalIntegrable fun t ht ↦ (((Real.continuousOn_log.mono fun _ hx ↦
      (hpos _ hx).ne').pow n).div continuousOn_id fun _ hx ↦ (hpos _ hx).ne') _ ht), sub_div]

private lemma stieltjesDiscrepancy_succ_sub_bounds (n : ℕ) {k : ℕ} (hk : Real.exp n ≤ k) :
    (Real.log (k + 1 : ℕ)) ^ n / (k + 1 : ℕ) - (Real.log k) ^ n / (k : ℝ) ≤
      Real.stieltjesDiscrepancy n (k + 1) - Real.stieltjesDiscrepancy n k ∧
      Real.stieltjesDiscrepancy n (k + 1) - Real.stieltjesDiscrepancy n k ≤ 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast ((Real.one_le_exp n.cast_nonneg).trans hk)
  have hle : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
  have hdiff : Real.stieltjesDiscrepancy n (k + 1) - Real.stieltjesDiscrepancy n k =
    (Real.log (k + 1 : ℕ)) ^ n / (k + 1 : ℕ) -
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (Real.log t) ^ n / t := by
    rw [Real.stieltjesDiscrepancy_def, Real.stieltjesDiscrepancy_def,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k),
      intervalIntegral_log_pow_div n hkpos (by positivity)]; push_cast; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ n / t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) := ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [Set.uIcc_of_le hle] at ht; have ht0 : t ≠ 0 := (hkpos.trans_le ht.1).ne'
    exact (((Real.continuousAt_log ht0).pow n).div continuousAt_id ht0).continuousWithinAt
  have hlow := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun _ ht ↦
    antitoneOn_log_pow_div n (hk.trans ht.1) (hk.trans (ht.1.trans ht.2)) ht.2
  have hhigh := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun _ ht ↦
    antitoneOn_log_pow_div n hk (hk.trans ht.1) ht.1
  simp only [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left] at hlow hhigh
  rw [hdiff]; exact ⟨by push_cast at hhigh ⊢; linarith, by push_cast at hlow ⊢; linarith⟩

private lemma stieltjesDiscrepancy_add_bounds (n : ℕ) {N : ℕ} (hN : Real.exp n ≤ N) (d : ℕ) :
    Real.stieltjesDiscrepancy n N - (Real.log N) ^ n / (N : ℝ) ≤
        Real.stieltjesDiscrepancy n (N + d) ∧
      Real.stieltjesDiscrepancy n (N + d) ≤ Real.stieltjesDiscrepancy n N := by
  have hfull : ∀ m : ℕ, Real.stieltjesDiscrepancy n N - (Real.log N) ^ n / (N : ℝ) +
        (Real.log (N + m : ℕ)) ^ n / (N + m : ℕ) ≤ Real.stieltjesDiscrepancy n (N + m) ∧
      Real.stieltjesDiscrepancy n (N + m) ≤ Real.stieltjesDiscrepancy n N := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hl, hh⟩ :=
        stieltjesDiscrepancy_succ_sub_bounds n (hN.trans (by exact_mod_cast Nat.le_add_right N m))
      rw [← Nat.add_assoc]; exact ⟨by linarith, by linarith⟩
  have hN1 : 1 ≤ N + d := Nat.le_add_right_of_le
    (by exact_mod_cast (Real.one_le_exp n.cast_nonneg).trans hN)
  have hnn : 0 ≤ (Real.log (N + d : ℕ)) ^ n / ((N + d : ℕ) : ℝ) :=
    div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) n) (by positivity)
  exact ⟨by linarith [(hfull d).1], (hfull d).2⟩

/-- Quantitative truncation bounds for `stieltjesConstant n` once $N \ge e^n$. -/
theorem stieltjesConstant_approx_bounds (n : ℕ) {N : ℕ} (hN : Real.exp n ≤ N) :
    0 ≤ Real.stieltjesDiscrepancy n N - stieltjesConstant n ∧
      Real.stieltjesDiscrepancy n N - stieltjesConstant n ≤ (Real.log N) ^ n / (N : ℝ) := by
  have htend := Real.tendsto_stieltjesDiscrepancy n
  have hle : Real.stieltjesConstant n ≤ Real.stieltjesDiscrepancy n N := le_of_tendsto htend <| by
    filter_upwards [Filter.eventually_ge_atTop N] with M hNM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
    exact (stieltjesDiscrepancy_add_bounds n hN d).2
  have hge : Real.stieltjesDiscrepancy n N - (Real.log N) ^ n / (N : ℝ) ≤
      Real.stieltjesConstant n :=
    ge_of_tendsto htend <| by
      filter_upwards [Filter.eventually_ge_atTop N] with M hNM
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
      exact (stieltjesDiscrepancy_add_bounds n hN d).1
  simp only [stieltjesConstant]
  exact ⟨by linarith, by linarith⟩

/-- The zeroth Stieltjes constant satisfies $0 < \gamma_0 < 1$. -/
theorem stieltjesConstant_zero_bounds : 0 < stieltjesConstant 0 ∧ stieltjesConstant 0 < 1 := by
  rw [stieltjesConstant, Real.stieltjesConstant_zero]
  exact ⟨by linarith [Real.one_half_lt_eulerMascheroniConstant],
    by linarith [Real.eulerMascheroniConstant_lt_two_thirds]⟩

/-- The first Stieltjes constant is strictly negative ($\gamma_1 < 0$). -/
theorem stieltjesConstant_one_neg : stieltjesConstant 1 < 0 := by
  rw [stieltjesConstant, ← Real.firstStieltjesConstant_eq]
  exact Real.firstStieltjesConstant_neg

private lemma isPreconnected_re_gt (a : ℝ) : IsPreconnected {z : ℂ | a < z.re} :=
  Convex.isPreconnected fun x hx y hy c d hc _ hcd ↦ by
    change a < (c • x + d • y).re; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hc with rfl | _
    · simp only [zero_add, zero_mul] at hcd ⊢; rw [hcd, one_mul]; exact hy
    · have : a * (c + d) = a := by rw [hcd, mul_one]
      nlinarith [show a < x.re from hx, show a < y.re from hy]

private lemma differentiable_nat_cpow_sub {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ (n : ℂ) ^ (c - z)) := by
  rw [show (fun z : ℂ ↦ (n : ℂ) ^ (c - z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * (c - z)) by
    ext z; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]]
  exact Complex.differentiable_exp.comp
    ((differentiable_const _).mul ((differentiable_const _).sub differentiable_id))

private lemma analytic_eq_riemannZeta_of_re_gt {a : ℝ} (ha : a < 2) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {z : ℂ | a < z.re})
    (hev : ∀ z : ℂ, 3 / 2 < z.re → G z = (z - 1) * riemannZeta z)
    {s : ℂ} (hs : a < s.re) (hs1 : s ≠ 1) : riemannZeta s = G s / (s - 1) := by
  let F : ℂ → ℂ := fun z ↦ (z - 1) * _root_.riemannZeta₀ z + 1
  have hF_eq : ∀ {z : ℂ}, z ≠ 1 → F z = (z - 1) * riemannZeta z := fun {z} hz ↦ by
    simp only [F, riemannZeta_eq_inv_sub_add hz]; field_simp [sub_ne_zero.mpr hz]; ring
  have hev' : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z - 2)).trans_lt hz
    rw [Complex.sub_re, Complex.re_ofNat] at h1
    have hre : 3 / 2 < z.re := by linarith [(abs_lt.mp h1).1]
    rw [hF_eq (fun h ↦ by rw [h, Complex.one_re] at hre; linarith), hev z hre]
  have heq := ((((differentiable_id.sub (differentiable_const 1)).mul
    differentiable_riemannZeta₀).add (differentiable_const 1)).differentiableOn.analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re))
    (isPreconnected_re_gt a) (by change a < (2 : ℂ).re; simpa using ha) hev' hs
  change F s = G s at heq; rw [hF_eq hs1] at heq
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hs1) (by linear_combination heq)

private lemma hasDerivAt_cpow_neg_add (x : ℝ) (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-w)) (-w * (x : ℂ) ^ (-(w + 1))) x := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hexp := (((Real.hasDerivAt_log hx.ne').ofReal_comp).mul_const (-w)).cexp
  rw [show Complex.exp ((Real.log x : ℂ) * (-w)) * (((x⁻¹ : ℝ) : ℂ) * (-w)) =
      -w * (x : ℂ) ^ (-(w + 1)) by
    rw [Complex.ofReal_log hx.le, ← Complex.cpow_def_of_ne_zero hxne, Complex.ofReal_inv,
      show -(w + 1) = -w + (-1 : ℂ) by ring, Complex.cpow_add _ _ hxne, Complex.cpow_neg_one]; ring]
    at hexp
  refine hexp.congr_of_eventuallyEq ?_; filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]

private lemma continuousAt_ofReal_cpow (x : ℝ) (hx : 0 < x) (w : ℂ) :
    ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ w) x := by
  simpa using (hasDerivAt_cpow_neg_add x hx (-w)).continuousAt

private lemma integrableOn_ofReal_cpow {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : 1 < w.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-w)) (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  refine (integrableOn_Ioi_rpow_of_lt (show -w.re < -1 by linarith) hNpos).mono'
    (ContinuousOn.aestronglyMeasurable (fun x hx ↦
      (continuousAt_ofReal_cpow x (hNpos.trans hx) (-w)).continuousWithinAt) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans hx), Complex.neg_re]

private lemma integral_Ioi_cpow_neg_add {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : 1 < w.re) :
    (∫ x in Set.Ioi (N : ℝ), (x : ℂ) ^ (-w)) = (N : ℂ) ^ (1 - w) / (w - 1) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hne : w - 1 ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre; linarith
  have htend : Tendsto (fun t : ℝ ↦ -((t : ℂ) ^ (1 - w) / (w - 1))) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hd := ((tendsto_rpow_neg_atTop (by linarith : 0 < w.re - 1)).div_const ‖w - 1‖)
    rw [zero_div] at hd; refine hd.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
      neg_sub]
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (((continuousAt_ofReal_cpow (N : ℝ) hNpos (1 - w)).div_const _).neg).continuousWithinAt
    (fun x hx ↦ by
      convert ((hasDerivAt_cpow_neg_add x (hNpos.trans hx) (w - 1)).div_const (w - 1)).neg using 1
      · ext t; congr 3; ring_nf
      · field_simp [hne]; congr 2; ring)
    (integrableOn_ofReal_cpow hN hw) htend

private lemma integral_Ioi_rpow_neg_one {α : ℝ} (hα : 1 < α) :
    (∫ x in Set.Ioi (1 : ℝ), x ^ (-α)) = 1 / (α - 1) := by
  have h1 := integral_Ioi_cpow_neg_add (le_refl 1) (w := (α : ℂ)) (by simp [hα])
  simp only [Nat.cast_one, Complex.one_cpow] at h1
  have hcast1 : ((∫ x in Set.Ioi (1 : ℝ), x ^ (-α) : ℝ) : ℂ) =
      ∫ x in Set.Ioi (1 : ℝ), ((x ^ (-α) : ℝ) : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
  have hcast : ((∫ x in Set.Ioi (1 : ℝ), x ^ (-α) : ℝ) : ℂ) =
      ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-(α : ℂ)) := by
    rw [hcast1]; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [Complex.ofReal_cpow (lt_trans zero_lt_one hx).le, Complex.ofReal_neg]
  rw [← hcast] at h1
  exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_div, Complex.ofReal_sub] using h1)

private lemma integral_nat_unit_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {N : ℕ} (hf : IntegrableOn f (Set.Ioi (N : ℝ))) (M : ℕ) :
    (∫ x in (N : ℝ)..((N + M : ℕ) : ℝ), f x) =
      ∑ k ∈ Finset.range M, ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), f x := by
  let a : ℕ → ℝ := fun k ↦ ((N + k : ℕ) : ℝ)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (f := f)
    (n := M) fun k _ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by
      simp only [a]; exact_mod_cast Nat.le_succ (N + k))).mpr
      (hf.mono_set fun x hx ↦ by
        simp only [a] at hx; exact lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right N k) hx.1)
  rw [show a 0 = (N : ℝ) by simp [a], show a M = ((N + M : ℕ) : ℝ) by rfl] at hsum; exact hsum.symm

private lemma tendsto_nat_add_cast (N : ℕ) :
    Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
  simpa [Nat.cast_add] using tendsto_atTop_add_const_left Filter.atTop (N : ℝ)
    tendsto_natCast_atTop_atTop

private lemma log_pow_le_const_mul_rpow (k : ℕ) {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) :
    (Real.log x) ^ k ≤ ((k + 1 : ℝ) / β) ^ k * x ^ β := by
  let α : ℝ := β / (k + 1 : ℝ); have hα : 0 < α := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : α * Real.log x ≤ x ^ α := by
    rw [Real.rpow_def_of_pos hxpos, mul_comm (Real.log x)]
    linarith [Real.add_one_le_exp (α * Real.log x)]
  have h2 : (x ^ α) ^ k ≤ x ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by
      calc α * (k : ℝ) = β * ((k : ℝ) / (k + 1)) := by simp only [α]; ring
        _ ≤ β * 1 := by gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
        _ = β := mul_one _)
  calc (Real.log x) ^ k = (α⁻¹ * (α * Real.log x)) ^ k := by
        rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ = ((k + 1 : ℝ) / β) ^ k * (α * Real.log x) ^ k := by rw [mul_pow]; simp [α, inv_div]
    _ ≤ ((k + 1 : ℝ) / β) ^ k * (x ^ α) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hα.le (Real.log_nonneg hx)) h1 k)
          (by positivity)
    _ ≤ ((k + 1 : ℝ) / β) ^ k * x ^ β := by gcongr

private lemma norm_mul_log_pow_cpow_le {φ : ℝ → ℂ} {M β : ℝ} (hφM : ∀ x : ℝ, ‖φ x‖ ≤ M)
    (hβ : 0 < β) (k : ℕ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ‖φ x * (-((Real.log x : ℂ))) ^ k * (x : ℂ) ^ (-(s + 1))‖ ≤
      M * ((k + 1 : ℝ) / β) ^ k * x ^ (β - (s.re + 1)) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg hx), Complex.norm_cpow_eq_rpow_re_of_pos hxpos,
    Complex.neg_re, Complex.add_re, Complex.one_re]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (hφM x) (log_pow_le_const_mul_rpow k hβ hx)
    (pow_nonneg (Real.log_nonneg hx) k) (le_trans (norm_nonneg _) (hφM x)))
    (Real.rpow_nonneg hxpos.le _)).trans_eq
    (by rw [mul_assoc, mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg, ← mul_assoc])

private lemma integrableOn_mul_log_pow_cpow {φ : ℝ → ℂ} {M : ℝ} (hφm : Measurable φ)
    (hφM : ∀ x : ℝ, ‖φ x‖ ≤ M) (k : ℕ) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ φ x * (-((Real.log x : ℂ))) ^ k * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  refine ((integrableOn_Ioi_rpow_of_lt (show -(1 + s.re / 2) < -1 by linarith)
      hNpos).const_mul (M * ((k + 1 : ℝ) / (s.re / 2)) ^ k)).mono'
    (((hφm.mul (((Complex.continuous_ofReal.measurable.comp
      Real.measurable_log).neg).pow_const k)).aestronglyMeasurable).mul
      (ContinuousOn.aestronglyMeasurable (fun x hx ↦
        (continuousAt_ofReal_cpow x (hNpos.trans hx) (-(s + 1))).continuousWithinAt)
        measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa only [show s.re / 2 - (s.re + 1) = -(1 + s.re / 2) by ring] using
    norm_mul_log_pow_cpow_le hφM (by positivity : 0 < s.re / 2) k
      ((by exact_mod_cast hN : (1 : ℝ) ≤ N).trans hx.le) s

private lemma hasDerivAt_integral_mul_log_pow_cpow {φ : ℝ → ℂ} {M : ℝ} (hφm : Measurable φ)
    (hφM : ∀ x : ℝ, ‖φ x‖ ≤ M) (k : ℕ) {N : ℕ} (hN : 1 ≤ N) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt (fun s : ℂ ↦ ∫ x in Set.Ioi (N : ℝ),
        φ x * (-((Real.log x : ℂ))) ^ k * (x : ℂ) ^ (-(s + 1)))
      (∫ x in Set.Ioi (N : ℝ),
        φ x * (-((Real.log x : ℂ))) ^ (k + 1) * (x : ℂ) ^ (-(s₀ + 1))) s₀ := by
  have hNpos : (0 : ℝ) < N := by positivity
  let δ : ℝ := s₀.re / 2; have hδ : 0 < δ := by positivity
  let C : ℝ := M * ((k + 2 : ℝ) / (δ / 2)) ^ (k + 1)
  let F : ℂ → ℝ → ℂ := fun s x ↦ φ x * (-((Real.log x : ℂ))) ^ k * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x ↦ φ x * (-((Real.log x : ℂ))) ^ (k + 1) * (x : ℂ) ^ (-(s + 1))
  have hball_re : ∀ s ∈ Metric.ball s₀ δ, δ ≤ s.re := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans hs.le)).1
    rw [Complex.sub_re] at hre; dsimp only [δ] at hre ⊢; linarith
  have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioi (N : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s x‖ ≤ C * x ^ (-(1 + δ / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx1 : 1 ≤ x := (by exact_mod_cast hN : (1 : ℝ) ≤ N).trans hx.le
    have hpow := Real.rpow_le_rpow_of_exponent_le hx1
      (by linarith [hball_re s hs] : δ / 2 - (s.re + 1) ≤ -(1 + δ / 2))
    have hC_eq : C = M * ((↑(k + 1) + 1 : ℝ) / (δ / 2)) ^ (k + 1) := by
      simp only [C]; push_cast; ring
    exact (norm_mul_log_pow_cpow_le hφM (by positivity : 0 < δ / 2) (k + 1) hx1 s).trans
      ((mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (le_trans (norm_nonneg _) (hφM x)) (by positivity))).trans_eq (by rw [hC_eq]))
  have hderiv : ∀ᵐ x ∂(volume.restrict (Set.Ioi (N : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun z : ℂ ↦ F z x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hxpos : 0 < x := hNpos.trans hx
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    have hexp : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (-(z + 1)))
        ((x : ℂ) ^ (-(s + 1)) * (-Complex.log (x : ℂ))) s := by
      rw [show (fun z : ℂ ↦ (x : ℂ) ^ (-(z + 1))) =
          fun z : ℂ ↦ Complex.exp (Complex.log (x : ℂ) * (-(z + 1))) by
        ext z; rw [Complex.cpow_def_of_ne_zero hxne]]
      simpa [Complex.cpow_def_of_ne_zero hxne] using
        ((((hasDerivAt_id s).add_const (1 : ℂ)).neg).const_mul (Complex.log (x : ℂ))).cexp
    convert hexp.const_mul (φ x * (-((Real.log x : ℂ))) ^ k) using 1
    simp only [F', Complex.ofReal_log hxpos.le, pow_succ]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds s₀ hδ)
    (by filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
        exact (integrableOn_mul_log_pow_cpow hφm hφM k hN
          (hδ.trans_le (hball_re s hs))).aestronglyMeasurable)
    (integrableOn_mul_log_pow_cpow hφm hφM k hN hs₀)
    (integrableOn_mul_log_pow_cpow hφm hφM (k + 1) hN hs₀).aestronglyMeasurable
    hbound ((integrableOn_Ioi_rpow_of_lt (show -(1 + δ / 2) < -1 by linarith) hNpos).const_mul C)
    hderiv).2

private lemma intervalIntegral_fract_congr {n : ℕ} (f g : ℝ → ℂ) :
    (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f (Int.fract x) * g x) =
      ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), f (x - (n : ℝ)) * g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ ((n + 1 : ℕ) : ℝ) by rw [ae_iff]; simp] with x hxne hx
  rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))] at hx
  have hxlt : x < (n : ℝ) + 1 := by push_cast at hx hxne; exact lt_of_le_of_ne hx.2 hxne
  rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1.le, hxlt⟩]; norm_cast

private lemma riemannZeta_eq_sum_add_div_sub_mul_integral_fract {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hgt1 : ∀ {w : ℂ}, 1 < w.re → riemannZeta w =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) / (w - 1) -
        w * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)) := by
    intro w hw
    have hunit : ∀ k : ℕ, 1 ≤ k → ((k + 1 : ℕ) : ℂ) ^ (-w) =
        (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-w)) -
          w * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)) := fun k hk ↦ by
      have hkpos : (0 : ℝ) < k := by positivity
      have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x : ℝ ↦ ((x - (k : ℝ) : ℝ) : ℂ)) (u' := fun _ ↦ (1 : ℂ))
        (v := fun x : ℝ ↦ (x : ℂ) ^ (-w)) (v' := fun x : ℝ ↦ -w * (x : ℂ) ^ (-(w + 1)))
        (fun x _ ↦ ((hasDerivAt_id' x).sub_const (k : ℝ)).ofReal_comp)
        (fun x hx ↦ by
          rw [Set.uIcc_of_le hkle] at hx; exact hasDerivAt_cpow_neg_add x (hkpos.trans_le hx.1) w)
        intervalIntegrable_const (ContinuousOn.intervalIntegrable fun x hx ↦ by
          rw [Set.uIcc_of_le hkle] at hx
          exact ((continuousAt_const (y := -w)).mul
            (continuousAt_ofReal_cpow x (hkpos.trans_le hx.1) (-(w + 1)))).continuousWithinAt)
      have hcongr : (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            ((x - (k : ℝ) : ℝ) : ℂ) * (-w * (x : ℂ) ^ (-(w + 1)))) =
          -w * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)) := by
        rw [← intervalIntegral_fract_congr (fun y : ℝ ↦ (y : ℂ)) _,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hcongr] at hibp
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, Complex.ofReal_one, one_mul,
        sub_self, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_natCast] at hibp ⊢
      push_cast at hibp ⊢; linear_combination -hibp
    have hint1 := integrableOn_ofReal_cpow hN hw
    have hint2 : IntegrableOn (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)))
        (Set.Ioi (N : ℝ)) := by
      simpa only [pow_zero, mul_one] using integrableOn_mul_log_pow_cpow
        measurable_ofReal_fract norm_ofReal_fract_le_one 0 hN (by linarith : 0 < w.re)
    have hfin : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 (N + M), (n : ℂ) ^ (-w)) =
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) +
          (∫ x in (N : ℝ)..((N + M : ℕ) : ℝ), (x : ℂ) ^ (-w)) -
          w * ∫ x in (N : ℝ)..((N + M : ℕ) : ℝ),
            ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 1)) := fun M ↦ by
      rw [integral_nat_unit_sum hint1 M, integral_nat_unit_sum hint2 M, Finset.mul_sum,
        add_sub_assoc, ← Finset.sum_sub_distrib]
      have hdiff : (∑ n ∈ Finset.Icc 1 (N + M), (n : ℂ) ^ (-w)) -
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) =
          ∑ k ∈ Finset.range M, ((N + k + 1 : ℕ) : ℂ) ^ (-w) := by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show N + (M + 1) = (N + M) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : 1 ≤ N + M + 1), Finset.sum_range_succ, ← ih]; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hunit (N + k) (by omega)] at hdiff
      linear_combination hdiff
    have hlhs : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 (N + M), (n : ℂ) ^ (-w))
        Filter.atTop (𝓝 (riemannZeta w)) := by
      have hsum := (((Complex.summable_one_div_nat_cpow (p := w)).mpr hw).hasSum.tendsto_sum_nat)
        |>.comp (tendsto_add_atTop_nat (N + 1))
      rw [← zeta_eq_tsum_one_div_nat_cpow hw] at hsum; refine hsum.congr fun M ↦ ?_
      have hsplit : ∑ n ∈ Finset.range (M + (N + 1)), 1 / (n : ℂ) ^ w =
          (1 / (0 : ℂ) ^ w) + ∑ n ∈ Finset.Icc 1 (N + M), (n : ℂ) ^ (-w) := by
        rw [show M + (N + 1) = (N + M) + 1 by omega, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _), zero_add,
          show (N + M).succ = Order.succ (N + M) from rfl, Finset.Ico_succ_right_eq_Icc,
          Nat.cast_zero]
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.cpow_neg, one_div]
      simp only [Function.comp_apply, hsplit, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hw),
        div_zero, zero_add]
    have hrhs1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint1
      (tendsto_nat_add_cast N)
    rw [integral_Ioi_cpow_neg_add hN hw] at hrhs1
    exact tendsto_nhds_unique hlhs (((((tendsto_const_nhds (x := ∑ n ∈ Finset.Icc 1 N,
      (n : ℂ) ^ (-w))).add hrhs1).sub ((tendsto_const_nhds (x := w)).mul
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint2
        (tendsto_nat_add_cast N))))).congr fun M ↦ (hfin M).symm)
  let G : ℂ → ℂ := fun z ↦ (z - 1) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) -
      z * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))) +
    (N : ℂ) ^ (1 - z)
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} :=
    (((differentiable_id.sub (differentiable_const 1)).differentiableOn.mul
      ((DifferentiableOn.fun_sum fun n hn ↦ by
        simpa [zero_sub] using
          (differentiable_nat_cpow_sub (Finset.mem_Icc.mp hn).1 0).differentiableOn).sub
        (differentiable_id.differentiableOn.mul fun z hz ↦
          ((hasDerivAt_integral_mul_log_pow_cpow measurable_ofReal_fract
            norm_ofReal_fract_le_one 0 hN hz).differentiableAt.differentiableWithinAt.congr
            (fun _ _ ↦ by simp) (by simp))))).add
      (differentiable_nat_cpow_sub hN 1).differentiableOn)
  have heq := analytic_eq_riemannZeta_of_re_gt (by norm_num) hG_diff (fun z hz ↦ by
    rw [hgt1 (by linarith)]; simp only [G]
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [h, Complex.one_re] at hz; linarith)
    field_simp [hz1]; ring) hs hs1
  rw [heq]; simp only [G]; field_simp [sub_ne_zero.mpr hs1]; ring

/-- The Laurent series expansion of $\zeta(s) - \frac{1}{s - 1}$ around $s = 1$ in terms of the
Stieltjes constants. -/
theorem zeta_laurentExpansion_at_one_stieltjes {s : ℂ} (hs : s ≠ 1) :
    HasSum (fun n : ℕ ↦
        ((-1 : ℂ) ^ n / (n.factorial : ℂ)) * (stieltjesConstant n : ℂ) * (s - 1) ^ n)
      (riemannZeta s - 1 / (s - 1)) := by
  have h := Complex.hasSum_riemannZeta_add_one (z := s - 1) (sub_ne_zero.mpr hs)
  rw [add_sub_cancel, ← one_div] at h
  exact h.congr_fun fun n ↦ by simp only [stieltjesConstant]; ring

/-- Equivalent `tsum` form of the Laurent expansion of $\zeta(s)$ around $s = 1$. -/
theorem zeta_eq_pole_add_tsum_stieltjes {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) +
      ∑' n : ℕ, ((-1 : ℂ) ^ n / (n.factorial : ℂ)) * (stieltjesConstant n : ℂ) * (s - 1) ^ n := by
  rw [(zeta_laurentExpansion_at_one_stieltjes hs).tsum_eq]; ring

/-- The regular part $\zeta(s) - \frac{1}{s - 1}$ tends to $\gamma_0$ as $s \to 1$. -/
theorem zeta_sub_pole_tendsto_stieltjesZero :
    Tendsto (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1)) (𝓝[≠] (1 : ℂ))
      (𝓝 (stieltjesConstant 0 : ℂ)) := by
  rw [stieltjesConstant, Real.stieltjesConstant_zero]
  exact tendsto_riemannZeta_sub_one_div

/-- For every real $R$, $|\gamma_n| / n! \cdot R^n \to 0$ as $n \to \infty$. -/
theorem tendsto_stieltjesConstant_div_factorial_mul_pow (R : ℝ) :
    Tendsto (fun n : ℕ ↦ |stieltjesConstant n| / (n.factorial : ℝ) * R ^ n) Filter.atTop (𝓝 0) := by
  by_cases hR : R = 0
  · subst hR; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hn)]
  · have hs : (1 + (R : ℂ)) ≠ 1 := fun h ↦ hR (Complex.ofReal_eq_zero.mp (by linear_combination h))
    have htend := (zeta_laurentExpansion_at_one_stieltjes hs).summable.tendsto_atTop_zero.norm
    simp_rw [show ∀ n : ℕ, ‖((-1 : ℂ) ^ n / (n.factorial : ℂ)) * (stieltjesConstant n : ℂ) *
        ((1 + (R : ℂ)) - 1) ^ n‖ = |stieltjesConstant n| / (n.factorial : ℝ) * |R| ^ n from
      fun n ↦ by rw [add_sub_cancel_left, norm_mul, norm_mul, norm_div, norm_pow, norm_pow,
        norm_neg, norm_one, one_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, one_div, inv_mul_eq_div]] at htend
    rw [norm_zero] at htend
    refine squeeze_zero_norm (fun n ↦ ?_) htend
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial), abs_pow]

/-- Arbitrary-rate exponential decay of the Taylor coefficients $|\gamma_n| / n!$: for every
$R > 0$, there exists $C > 0$ such that $|\gamma_n| / n! \le C / R^n$ for all $n$. -/
theorem stieltjesConstant_div_factorial_exp_decay {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |stieltjesConstant n| / (n.factorial : ℝ) ≤ C / R ^ n := by
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_stieltjesConstant_div_factorial_mul_pow R)) 1 zero_lt_one
  let f : ℕ → ℝ := fun n ↦ |stieltjesConstant n| / (n.factorial : ℝ) * R ^ n
  by_cases hN0 : N = 0
  · refine ⟨1, zero_lt_one, fun n ↦ (le_div_iff₀ (pow_pos hR n)).mpr ?_⟩
    have h1 := hN n (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  · let C : ℝ := max 1 ((Finset.range N).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)⟩ f)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun n ↦ (le_div_iff₀ (pow_pos hR n)).mpr ?_⟩
    by_cases hn : n < N
    · exact le_trans (Finset.le_sup' f (Finset.mem_range.mpr hn)) (le_max_right _ _)
    · have h1 := hN n (Nat.le_of_not_lt hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact le_trans h1.le (le_max_left _ _)

private lemma norm_riemannZeta₀_le_four_on_sphere {z : ℂ}
    (hz : z ∈ Metric.sphere (1 : ℂ) (1 / 2 : ℝ)) : ‖_root_.riemannZeta₀ z‖ ≤ 4 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hzne1 : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hz; norm_num at hz
  have hre_ge : (1 / 2 : ℝ) ≤ z.re := by
    have h1 := (Complex.abs_re_le_norm (z - 1)).trans_eq hz
    rw [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
  have hnorm_z : ‖z‖ ≤ 3 / 2 := by
    have htri := norm_add_le (z - 1) 1; rw [sub_add_cancel, hz, norm_one] at htri; linarith
  have hrep := riemannZeta_eq_sum_add_div_sub_mul_integral_fract (le_refl 1) (by linarith) hzne1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow] at hrep
  have hsub : _root_.riemannZeta₀ z =
      1 - z * (∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))) := by
    rw [eq_sub_iff_add_eq'.mpr (riemannZeta_eq_inv_sub_add hzne1).symm, hrep]
    field_simp [sub_ne_zero.mpr hzne1]; ring
  have hint_le : ‖∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))‖ ≤
      1 / z.re := by
    have hioi := integral_Ioi_rpow_neg_one (by linarith : 1 < z.re + 1)
    rw [add_sub_cancel_right] at hioi
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (hioi ▸ ?_)
    refine MeasureTheory.setIntegral_mono_on
      (by simpa [IntegrableOn] using (integrableOn_mul_log_pow_cpow
        measurable_ofReal_fract norm_ofReal_fract_le_one 0 (le_refl 1) (by linarith)).norm)
      (integrableOn_Ioi_rpow_of_lt (show -(z.re + 1) < -1 by linarith) zero_lt_one)
      measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.neg_re, Complex.add_re, Complex.one_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hxpos.le _) (abs_fract_le_one x)
  have hint_2 : ‖∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))‖ ≤ 2 :=
    hint_le.trans ((div_le_div_of_nonneg_left zero_le_one (by norm_num) hre_ge).trans_eq
      (by norm_num))
  rw [hsub]
  calc ‖1 - z * ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))‖
      ≤ 1 + ‖z‖ * ‖∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(z + 1))‖ :=
        (norm_sub_le _ _).trans (by rw [norm_one, norm_mul])
    _ ≤ 1 + (3 / 2) * 2 := by gcongr
    _ = 4 := by norm_num

/-- Explicit Cauchy-integral estimate on the normalized Stieltjes constants:
$|\gamma_n| / n! \le 4 \cdot 2^n$ for all $n \in \mathbb{N}$. -/
theorem abs_stieltjesConstant_div_factorial_le (n : ℕ) :
    |stieltjesConstant n| / (n.factorial : ℝ) ≤ 4 * (2 : ℝ) ^ n := by
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hcauchy := (differentiable_riemannZeta₀.differentiableOn :
    DifferentiableOn ℂ _root_.riemannZeta₀
      (Metric.closedBall (1 : ℂ) (1 / 2 : ℝ))).circleIntegral_one_div_sub_center_pow_smul hR n
  have hbound : ‖∮ z in C((1 : ℂ), (1 / 2 : ℝ)), (1 / (z - 1) ^ (n + 1)) • _root_.riemannZeta₀ z‖ ≤
      2 * Real.pi * (1 / 2 : ℝ) * (4 * (2 : ℝ) ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (c := (1 : ℂ)) (R := (1 / 2 : ℝ))
      (C := 4 * (2 : ℝ) ^ (n + 1)) hR.le fun z hz ↦ ?_
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow,
      show ‖z - 1‖ = 1 / 2 by rwa [Metric.mem_sphere, dist_eq_norm] at hz,
      show (1 : ℝ) / (1 / 2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) by simp [one_div]]
    exact (mul_le_mul_of_nonneg_left (norm_riemannZeta₀_le_four_on_sphere hz)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))).trans_eq (mul_comm _ 4)
  rw [hcauchy, Complex.iteratedDeriv_riemannZeta₀_one n, smul_eq_mul, norm_mul, norm_mul, norm_div,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs,
    show 2 * Real.pi * (1 / 2 : ℝ) * (4 * (2 : ℝ) ^ (n + 1)) = 2 * Real.pi * (4 * (2 : ℝ) ^ n) by
      rw [pow_succ]; ring, div_mul_eq_mul_div, mul_div_assoc] at hbound
  exact le_of_mul_le_mul_left hbound (by positivity)

/-! ### Section 2: Special Values at Integers and Higher-Order Euler--Maclaurin Continuation -/

/-- Bernoulli-number evaluation of $\zeta(-n)$ for every $n \in \mathbb{N}$. -/
theorem zeta_negativeInt_eq_bernoulli (n : ℕ) :
    riemannZeta (-(n : ℂ)) = (-1 : ℂ) ^ n * (bernoulli (n + 1) : ℂ) / ((n : ℂ) + 1) :=
  riemannZeta_neg_nat_eq_bernoulli n

/-- Value of the Riemann zeta function at $s = 0$: $\zeta(0) = -1/2$. -/
theorem zeta_zero_eq_neg_half : riemannZeta 0 = -1 / 2 := riemannZeta_zero

/-- Value of the Riemann zeta function at $s = -1$: $\zeta(-1) = -1/12$. -/
theorem zeta_neg_one_eq : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  simp only [Nat.cast_one, pow_one, one_add_one_eq_two, bernoulli_two, Rat.cast_inv,
    Rat.cast_ofNat] at h
  rw [h]; norm_num

/-- Value of the Riemann zeta function at $s = -3$: $\zeta(-3) = 1/120$. -/
theorem zeta_neg_three_eq : riemannZeta (-3) = 1 / 120 := by
  have h4 := riemannZeta_two_mul_nat (k := 2) (by decide)
  rw [show (2 * (2 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four] at h4
  have hpi : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hb4 : (bernoulli 4 : ℂ) = -1 / 30 := by
    have h4' : (Real.pi : ℂ) ^ 4 / 90 =
        (-1 : ℂ) ^ 3 * 2 ^ 3 * (Real.pi : ℂ) ^ 4 * (bernoulli 4 : ℂ) / 24 := by
      simpa [show (4 : ℕ).factorial = 24 by decide] using h4
    have h4''' := mul_right_cancel₀ hpi (by linear_combination h4' :
      (1 / 90 : ℂ) * (Real.pi : ℂ) ^ 4 =
        ((-1 : ℂ) ^ 3 * 2 ^ 3 * (bernoulli 4 : ℂ) / 24) * (Real.pi : ℂ) ^ 4)
    linear_combination 3 * h4'''
  have h3 := riemannZeta_neg_nat_eq_bernoulli 3
  rw [show ((3 : ℕ) : ℂ) = 3 by norm_num, show (3 + 1 : ℕ) = 4 by decide, hb4] at h3
  rw [h3]; norm_num

/-- Trivial zeros of $\zeta(s)$ at negative even integers: $\zeta(-2k) = 0$ for $k \ge 1$. -/
theorem zeta_trivial_zeros {k : ℕ} (hk : 1 ≤ k) : riemannZeta (-2 * (k : ℂ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa [Nat.succ_eq_add_one, Nat.cast_add, mul_add] using riemannZeta_neg_two_mul_nat_add_one m

/-- Euler's evaluation of $\zeta(2k)$ for $k \ge 1$ in terms of Bernoulli numbers. -/
theorem zeta_two_mul_nat_eq_bernoulli {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * (k : ℂ)) =
      (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
        (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) :=
  riemannZeta_two_mul_nat (by omega)

private lemma exists_bound_bernoulliFun (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖((bernoulliFun m (Int.fract x) : ℝ) : ℂ)‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (continuous_bernoulliFun (k := m)).abs.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (hM₀ ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩)
    (le_max_left _ _)

private lemma measurable_bernoulliFun_fract (m : ℕ) :
    Measurable (fun x : ℝ ↦ ((bernoulliFun m (Int.fract x) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    ((continuous_bernoulliFun (k := m)).measurable.comp measurable_fract)

/-- Order-1 Euler--Maclaurin representation of $\zeta(s)$ on $\{\mathrm{Re}(s) > 0, s \neq 1\}$. -/
theorem zeta_eulerMaclaurin_order_one {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) - s * ∫ x in Set.Ioi (N : ℝ),
          ((bernoulliFun 1 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_bernoulliFun 1
  have hintB : IntegrableOn (fun x : ℝ ↦
      ((bernoulliFun 1 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
    simpa only [pow_zero, mul_one] using
      integrableOn_mul_log_pow_cpow (measurable_bernoulliFun_fract 1) hM 0 hN hs
  have hsplit : (∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) =
      (∫ x in Set.Ioi (N : ℝ), ((bernoulliFun 1 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) +
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) / s := by
    have hre1 : 1 < (s + 1).re := by simp [hs]
    rw [show (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) = fun x : ℝ ↦
        ((bernoulliFun 1 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) +
          (1 / 2 : ℂ) * (x : ℂ) ^ (-(s + 1)) by ext x; rw [bernoulliFun_one]; push_cast; ring,
      MeasureTheory.integral_add hintB ((integrableOn_ofReal_cpow hN hre1).const_mul _),
      MeasureTheory.integral_const_mul, integral_Ioi_cpow_neg_add hN hre1]
    congr 1; ring_nf
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  rw [riemannZeta_eq_sum_add_div_sub_mul_integral_fract hN hs hs1, hsplit]; field_simp [hs0]; ring

private lemma eulerMaclaurin_step_integral {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Set.Ioi (N : ℝ),
        ((bernoulliFun k (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k : ℂ)))) =
      -((bernoulli (k + 1) : ℂ) / ((k : ℂ) + 1)) * (N : ℂ) ^ (-(s + (k : ℂ))) +
        ((s + (k : ℂ)) / ((k : ℂ) + 1)) * ∫ x in Set.Ioi (N : ℝ),
          ((bernoulliFun (k + 1) (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k + 1 : ℕ))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_re : 0 < (s + (k : ℂ)).re := by simp; linarith
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_bernoulliFun k
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_bernoulliFun (k + 1)
  have hint1 : IntegrableOn (fun x : ℝ ↦
      ((bernoulliFun k (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k : ℂ)))) (Set.Ioi (N : ℝ)) := by
    simpa only [pow_zero, mul_one, show s + ((k : ℂ) - 1) + 1 = s + (k : ℂ) by ring] using
      integrableOn_mul_log_pow_cpow (measurable_bernoulliFun_fract k) hM₁ 0 hN
        (s := s + ((k : ℂ) - 1)) (by simp; linarith)
  have hint2 : IntegrableOn (fun x : ℝ ↦ ((bernoulliFun (k + 1) (Int.fract x) : ℝ) : ℂ) *
      (x : ℂ) ^ (-(s + (k + 1 : ℕ)))) (Set.Ioi (N : ℝ)) := by
    simpa only [pow_zero, mul_one, Nat.cast_add, Nat.cast_one,
      show s + (k : ℂ) + 1 = s + ((k : ℂ) + 1) by ring] using
      integrableOn_mul_log_pow_cpow (measurable_bernoulliFun_fract (k + 1)) hM₂ 0 hN
        (s := s + (k : ℂ)) (by simp; linarith)
  let A : ℕ → ℂ := fun n ↦ ((bernoulli (k + 1) : ℂ) / ((k : ℂ) + 1)) * (n : ℂ) ^ (-(s + (k : ℂ)))
  have hstep : ∀ n : ℕ, N ≤ n → (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
      ((bernoulliFun k (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k : ℂ)))) =
      (A (n + 1) - A n) + ((s + (k : ℂ)) / ((k : ℂ) + 1)) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((bernoulliFun (k + 1) (Int.fract x) : ℝ) : ℂ) *
          (x : ℂ) ^ (-(s + (k + 1 : ℕ))) := fun n hn ↦ by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    let u : ℝ → ℂ := fun x ↦ ((bernoulliFun (k + 1) (x - (n : ℝ)) : ℝ) : ℂ) / ((k : ℂ) + 1)
    let v' : ℝ → ℂ := fun x ↦ -(s + (k : ℂ)) * (x : ℂ) ^ (-(s + (k + 1 : ℕ)))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := u) (u' := fun x ↦ ((bernoulliFun k (x - (n : ℝ)) : ℝ) : ℂ))
      (v := fun x : ℝ ↦ (x : ℂ) ^ (-(s + (k : ℂ)))) (v' := v')
      (fun x _ ↦ by
        have hd := (((antideriv_bernoulliFun k (x - (n : ℝ))).comp x
          ((hasDerivAt_id' x).sub_const (n : ℝ))).mul_const 1).ofReal_comp
        convert hd using 1
        · ext y; simp [u]
        · push_cast; simp)
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hnle] at hx
        convert hasDerivAt_cpow_neg_add x (hnpos.trans_le hx.1) (s + (k : ℂ)) using 2
        push_cast; ring_nf)
      ((Complex.continuous_ofReal.comp ((continuous_bernoulliFun (k := k)).comp
        ((continuous_id (X := ℝ)).sub continuous_const))).intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable fun x hx ↦ by
        rw [Set.uIcc_of_le hnle] at hx
        exact ((continuousAt_const (y := -(s + (k : ℂ)))).mul
          (continuousAt_ofReal_cpow x (hnpos.trans_le hx.1) _)).continuousWithinAt)
    have hval1 : u ((n + 1 : ℕ) : ℝ) = (bernoulli (k + 1) : ℂ) / ((k : ℂ) + 1) := by
      simp only [u, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        bernoulliFun_endpoints_eq_of_ne_one (by omega : k + 1 ≠ 1), bernoulliFun_eval_zero]; rfl
    have hval0 : u (n : ℝ) = (bernoulli (k + 1) : ℂ) / ((k : ℂ) + 1) := by
      simp only [u, sub_self, bernoulliFun_eval_zero]; rfl
    have hcongrR : (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), u x * v' x) =
        -((s + (k : ℂ)) / ((k : ℂ) + 1)) * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((bernoulliFun (k + 1) (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k + 1 : ℕ))) := by
      rw [show (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), u x * v' x) = -((s + (k : ℂ)) / ((k : ℂ) + 1)) *
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
            ((bernoulliFun (k + 1) (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k + 1 : ℕ))) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by simp only [u, v']; ring]
      congr 1; exact (intervalIntegral_fract_congr (fun y : ℝ ↦ (bernoulliFun (k +
        1) y : ℂ)) _).symm
    have hibp' : (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((bernoulliFun k (x - (n : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k : ℂ)))) =
        (u ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + (k : ℂ))) -
          u (n : ℝ) * ((n : ℝ) : ℂ) ^ (-(s + (k : ℂ)))) -
          ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), u x * v' x := by
      rw [hibp]; ring
    rw [intervalIntegral_fract_congr (fun y : ℝ ↦ (bernoulliFun k y : ℂ)) _, hibp', hval1, hval0,
      hcongrR]
    simp only [A, Complex.ofReal_natCast]; ring
  have hfin : ∀ M : ℕ, (∫ x in (N : ℝ)..((N + M : ℕ) : ℝ),
      ((bernoulliFun k (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k : ℂ)))) =
      (A (N + M) - A N) + ((s + (k : ℂ)) / ((k : ℂ) + 1)) * ∫ x in (N : ℝ)..((N + M : ℕ) : ℝ),
        ((bernoulliFun (k + 1) (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (k + 1 : ℕ))) :=
          fun M ↦ by
    rw [integral_nat_unit_sum hint1 M, integral_nat_unit_sum hint2 M, Finset.mul_sum,
      Finset.sum_congr rfl fun j _ ↦ hstep (N + j) (by omega), Finset.sum_add_distrib]
    have htel : ∑ j ∈ Finset.range M, (A (N + j + 1) - A (N + j)) = A (N + M) - A N := by
      simpa only [Nat.add_assoc, Nat.add_zero] using Finset.sum_range_sub (fun j ↦ A (N + j)) M
    rw [htel]
  have hA : Tendsto (fun M : ℕ ↦ A (N + M)) Filter.atTop (𝓝 0) := by
    rw [← mul_zero ((bernoulli (k + 1) : ℂ) / ((k : ℂ) + 1))]
    refine tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    refine ((tendsto_rpow_neg_atTop hk_re).comp (tendsto_nat_add_cast N)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M _
    rw [Function.comp_apply, show ((N + M : ℕ) : ℂ) = (((N + M : ℕ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
  have hrhs := (((hA.sub tendsto_const_nhds).add (tendsto_const_nhds.mul
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint2
      (tendsto_nat_add_cast N)))).congr fun M ↦ (hfin M).symm)
  rw [zero_sub] at hrhs
  simpa only [A, neg_mul] using tendsto_nhds_unique
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint1
      (tendsto_nat_add_cast N)) hrhs

/-- General order-$m$ Euler--Maclaurin analytic continuation of $\zeta(s)$ to
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1 - m,\; s \neq 1\}$. -/
theorem zeta_eulerMaclaurin_continuation {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {s : ℂ} (hs : (1 - (m : ℝ)) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        (∑ k ∈ Finset.Icc 1 (m - 1),
          ((bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ)) *
            (∏ j ∈ Finset.range k, (s + (j : ℂ))) * (N : ℂ) ^ (-(s + (k : ℂ)))) -
        (1 / (m.factorial : ℂ)) * (∏ j ∈ Finset.range m, (s + (j : ℂ))) *
          ∫ x in Set.Ioi (N : ℝ),
            ((bernoulliFun m (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + (m : ℂ))) := by
  have hgt0 : ∀ r : ℕ, 1 ≤ r → ∀ {w : ℂ}, 0 < w.re → w ≠ 1 → riemannZeta w =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) / (w - 1) -
        (1 / 2 : ℂ) * (N : ℂ) ^ (-w) +
        (∑ k ∈ Finset.Icc 1 (r - 1), ((bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ)) *
          (∏ j ∈ Finset.range k, (w + (j : ℂ))) * (N : ℂ) ^ (-(w + (k : ℂ)))) -
        (1 / (r.factorial : ℂ)) * (∏ j ∈ Finset.range r, (w + (j : ℂ))) *
          ∫ x in Set.Ioi (N : ℝ),
            ((bernoulliFun r (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(w + (r : ℂ))) := by
    intro r hr; induction r with
    | zero => omega
    | succ r ih =>
      intro w hw hw1
      rcases eq_or_lt_of_le hr with h1 | hgt
      · have hr0 : r = 0 := by omega
        subst hr0; simpa using zeta_eulerMaclaurin_order_one hN hw hw1
      · have hsum_step : (∑ k ∈ Finset.Icc 1 r,
            ((bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ)) *
              (∏ j ∈ Finset.range k, (w + (j : ℂ))) * (N : ℂ) ^ (-(w + (k : ℂ)))) =
            (∑ k ∈ Finset.Icc 1 (r - 1), ((bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ)) *
                (∏ j ∈ Finset.range k, (w + (j : ℂ))) * (N : ℂ) ^ (-(w + (k : ℂ)))) +
            ((bernoulli (r + 1) : ℂ) / ((r + 1).factorial : ℂ)) *
              (∏ j ∈ Finset.range r, (w + (j : ℂ))) * (N : ℂ) ^ (-(w + (r : ℂ))) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
          rw [show r - 1 + 1 = r by omega]
        rw [ih (by omega) hw hw1, eulerMaclaurin_step_integral hN (by omega : 1 ≤ r) hw,
          show r + 1 - 1 = r by omega, hsum_step, Finset.prod_range_succ, Nat.factorial_succ,
          Nat.cast_mul]
        simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
  let U : Set ℂ := {z : ℂ | 1 - (m : ℝ) < z.re}
  let G : ℂ → ℂ := fun z ↦ (z - 1) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-z) +
      (∑ k ∈ Finset.Icc 1 (m - 1), ((bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ)) *
        (∏ j ∈ Finset.range k, (z + (j : ℂ))) * (N : ℂ) ^ (-(z + (k : ℂ)))) -
      (1 / (m.factorial : ℂ)) * (∏ j ∈ Finset.range m, (z + (j : ℂ))) *
        ∫ x in Set.Ioi (N : ℝ),
          ((bernoulliFun m (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(z + (m : ℂ)))) +
      (N : ℂ) ^ (1 - z)
  obtain ⟨M, _, hM⟩ := exists_bound_bernoulliFun m
  have hprod_range (k : ℕ) :
      Differentiable ℂ (fun z : ℂ ↦ ∏ j ∈ Finset.range k, (z + (j : ℂ))) := by
    induction k with
    | zero => simp [differentiable_const]
    | succ k ih =>
      convert ih.mul (differentiable_id.add (differentiable_const (k : ℂ))) using 2
      simp [Finset.prod_range_succ]
  have hG_diff : DifferentiableOn ℂ G U := by
    have hsum1 : Differentiable ℂ (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) :=
      Differentiable.fun_sum fun n hn ↦ by
        simpa [zero_sub] using differentiable_nat_cpow_sub (Finset.mem_Icc.mp hn).1 0
    have hsum2 : Differentiable ℂ (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 (m - 1),
        ((bernoulli (k + 1) : ℂ) / ((k + 1).factorial : ℂ)) *
          (∏ j ∈ Finset.range k, (z + (j : ℂ))) * (N : ℂ) ^ (-(z + (k : ℂ)))) :=
      Differentiable.fun_sum fun k _ ↦ (((differentiable_const _).mul (hprod_range k)).mul
        (by convert differentiable_nat_cpow_sub hN (-(k : ℂ)) using 2; ring_nf))
    have hN0_diff : Differentiable ℂ (fun z : ℂ ↦ (N : ℂ) ^ (-z)) := by
      simpa [zero_sub] using differentiable_nat_cpow_sub hN 0
    have hint_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x in Set.Ioi (N : ℝ),
        ((bernoulliFun m (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(z + (m : ℂ)))) U :=
      fun z hz ↦ ((hasDerivAt_integral_mul_log_pow_cpow (measurable_bernoulliFun_fract m) hM 0 hN
        (s₀ := z + ((m : ℂ) - 1)) (by change 1 - (m : ℝ) < z.re at hz; simp; linarith)).comp z
        ((hasDerivAt_id z).add_const ((m : ℂ) - 1))).differentiableAt.differentiableWithinAt.congr
        (fun w _ ↦ by
          simp only [Function.comp_apply, pow_zero, mul_one]; congr 2; ext x; dsimp; ring_nf)
        (by
          simp only [Function.comp_apply, pow_zero, mul_one]; congr 2; ext x; dsimp; ring_nf)
    exact (((differentiable_id (𝕜 := ℂ)).sub (differentiable_const (1 : ℂ))).differentiableOn.mul
      (((hsum1.sub ((differentiable_const _).mul hN0_diff)).add hsum2).differentiableOn.sub
        (((differentiable_const _).mul (hprod_range m)).differentiableOn.mul hint_diff))).add
      (differentiable_nat_cpow_sub hN 1).differentiableOn
  have heq := analytic_eq_riemannZeta_of_re_gt (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
    hG_diff (fun z hz ↦ by
      rw [hgt0 m hm (by linarith) (fun h ↦ by rw [h, Complex.one_re] at hz; linarith)]
      simp only [G]
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [h, Complex.one_re] at hz; linarith)
      field_simp [hz1]; ring) hs hs1
  rw [heq]; simp only [G]; field_simp [sub_ne_zero.mpr hs1]; ring

end NumberTheory.SelbergStieltjesApery
