module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.RiemannZeta.StieltjesLaurentHadamard.StieltjesLaurent
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Phragmén--Lindelöf Vertical-Strip Convexity Bound for $\zeta(s)$

Convexity estimates for `riemannZeta` in the critical strip $0 \le \mathrm{Re}(s) \le 1$ under
standard Lean axioms (zero `sorry`, zero external megatheorems), corresponding to
`ZetaConvexity.tex`:
- Vertical-strip convexity bound
  $|\zeta(\sigma + i t)| \le C (1 + |t|)^{(1 - \sigma)/2 + \varepsilon}$ for $\sigma \in [0, 1]$
  and $|t| \ge 1$.
- Critical-line specialization $|\zeta(1/2 + i t)| \le C (1 + |t|)^{1/4 + \varepsilon}$.

## Main declarations

* `NumberTheory.SelbergStieltjesApery.zeta_verticalStrip_convexityBound`:
  Phragmén--Lindelöf vertical-strip convexity bound
  $\|\zeta(\sigma + i t)\| \le C (1 + |t|)^{(1 - \sigma)/2 + \varepsilon}$ on $[0, 1]$.
* `NumberTheory.SelbergStieltjesApery.zeta_criticalLine_convexityBound`:
  critical-line specialization
  $\|\zeta(1/2 + i t)\| \le C (1 + |t|)^{1/4 + \varepsilon}$ for $|t| \ge 1$.
-/

public section

namespace NumberTheory.SelbergStieltjesApery

open scoped BigOperators Topology ComplexOrder
open Filter MeasureTheory Set Asymptotics Complex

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

private lemma integral_Ioi_rpow_neg_one {α : ℝ} (hα : 1 < α) :
    (∫ x in Set.Ioi (1 : ℝ), x ^ (-α)) = 1 / (α - 1) := by
  have hne : α - 1 ≠ 0 := by linarith
  have h1 : (1 : ℝ) ^ (1 - α) = 1 := Real.one_rpow _
  have htend : Tendsto (fun t : ℝ ↦ -(t ^ (1 - α) / (α - 1))) Filter.atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(0 / (α - 1)) by simp]
    refine (((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).congr' ?_).div_const _).neg
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t _
    rw [neg_sub]
  simpa only [Pi.neg_apply, h1, zero_sub, neg_neg] using
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (((Real.continuousAt_rpow_const (1 : ℝ) (1 - α)
      (Or.inl one_ne_zero)).div_const _).neg).continuousWithinAt
    (fun x hx ↦ by
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      have hd := ((Real.hasDerivAt_rpow_const (p := 1 - α)
        (Or.inl hxpos.ne')).div_const (α - 1)).neg
      convert hd using 1
      rw [show (1 - α) - 1 = -α by ring]
      field_simp [hne]; ring)
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one) htend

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

private lemma norm_riemannZeta_le_one_add_inv {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  refine (TauCeti.norm_riemannZeta_le hs).trans ?_
  refine le_of_tendsto (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).tendsto_sum_nat ?_
  have hint_oi : IntegrableOn (fun x : ℝ ↦ x ^ (-s.re)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hsum_le : ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ (-s.re)) ≤
        1 + ∫ x in (1 : ℝ)..(M : ℝ), x ^ (-s.re) := fun M hM ↦ by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM
    induction K with
    | zero => simp
    | succ K ih =>
      rw [← add_assoc 1 K 1, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hpos : (0 : ℝ) < (1 + K : ℕ) := by positivity
      have hle : ((1 + K : ℕ) : ℝ) ≤ ((1 + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (1 + K)
      have hstep : (((1 + K : ℕ) : ℝ) + 1) ^ (-s.re) ≤
          ∫ x in ((1 + K : ℕ) : ℝ)..((1 + K + 1 : ℕ) : ℝ), x ^ (-s.re) := by
        have hint := ContinuousOn.intervalIntegrable (μ := volume) fun x hx ↦ by
          rw [Set.uIcc_of_le hle] at hx
          exact (Real.continuousAt_rpow_const x (-s.re)
            (Or.inl (hpos.trans_le hx.1).ne')).continuousWithinAt
        simpa [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one] using
          intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume)) hint
            fun x hx ↦ Real.rpow_le_rpow_of_nonpos (hpos.trans_le hx.1)
              (by push_cast at hx ⊢; exact hx.2) (by linarith)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast (by omega : 1 ≤
          1 + K))).mpr
          (hint_oi.mono_set fun _ hx ↦ hx.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          (hint_oi.mono_set fun _ hx ↦ lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤
            1 + K)) hx.1))
      have ih' := ih (by omega); push_cast at ih' hstep hadj ⊢; linarith
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hle_oi : (∫ x in (1 : ℝ)..(M : ℝ), x ^ (-s.re)) ≤ 1 / (s.re - 1) := by
    rw [← integral_Ioi_rpow_neg_one hs, intervalIntegral.integral_of_le (by exact_mod_cast hM)]
    exact MeasureTheory.setIntegral_mono_set (by simpa using hint_oi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact Real.rpow_nonneg (lt_trans zero_lt_one hx).le _)
      (Eventually.of_forall fun _ hx ↦ hx.1)
  linarith [hsum_le M hM]

private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_sub, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]

private lemma exists_norm_chi_factor_le {B : ℝ} (hB : 1 / 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ B →
      ‖2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * Complex.cos (Real.pi * s / 2)‖ ≤
        C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  let C₀ : ℝ := 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * (1 / 2))
  let C₁ : ℝ := Real.log (2 * Real.pi) / 2 + C₀ + (Real.pi / 2) * B + B * Real.log (B + 1) - 1 / 2
  refine ⟨2 * (2 * Real.pi) ^ (-1 / 2 : ℝ) * Real.exp C₁, by positivity, fun s hs1 hs2 ↦ ?_⟩
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs1; linarith
  have hre_pos : 0 < s.re := by linarith
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖s‖ := hs1.trans (Complex.re_le_norm s)
  have harg_half : |s.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre_pos.le
  have hstirl := TauCeti.abs_log_norm_Gamma_sub_stirling_le (by positivity : 0 < Real.pi / 4)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hs0
  have hcos_lt : Real.cos (Real.pi / 4) < 1 := by
    rw [Real.cos_pi_div_four]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hc0_le : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖s‖) ≤ C₀ :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hnorm_ge (pow_nonneg (sub_nonneg.mpr hcos_lt.le) 3))
  have hlogG : Real.log ‖Complex.Gamma s‖ ≤
      (s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2 + C₀ := by
    linarith [(abs_le.mp hstirl).2]
  have harg_im : Real.pi * |s.im| / 2 - s.im * s.arg ≤ (Real.pi / 2) * B := by
    have hprod : s.im * s.arg = |s.im| * |s.arg| := by
      rcases le_or_gt 0 s.im with him | him
      · rw [abs_of_nonneg him, abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)]
      · rw [abs_of_neg him, abs_of_neg (Complex.arg_neg_iff.mpr him)]; ring
    have hcos_arg := Real.one_sub_mul_le_cos (abs_nonneg s.arg) harg_half
    rw [Real.cos_abs, Complex.cos_arg hs0] at hcos_arg
    have hdiff : Real.pi / 2 - |s.arg| ≤ (Real.pi / 2) * (s.re / ‖s‖) := by
      have h1 := mul_le_mul_of_nonneg_left hcos_arg (by positivity : 0 ≤ Real.pi / 2)
      have h2 : Real.pi / 2 * (1 - 2 / Real.pi * |s.arg|) = Real.pi / 2 - |s.arg| := by
        field_simp [Real.pi_ne_zero]
      linarith
    calc Real.pi * |s.im| / 2 - s.im * s.arg
        = |s.im| * (Real.pi / 2 - |s.arg|) := by rw [hprod]; ring
      _ ≤ |s.im| * ((Real.pi / 2) * (s.re / ‖s‖)) :=
          mul_le_mul_of_nonneg_left hdiff (abs_nonneg s.im)
      _ = (Real.pi / 2) * s.re * (|s.im| / ‖s‖) := by ring
      _ ≤ (Real.pi / 2) * B * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs2 (by positivity))
            ((div_le_one (by linarith)).mpr (Complex.abs_im_le_norm s)) (by positivity)
              (by positivity)
      _ = (Real.pi / 2) * B := mul_one _
  have hlog_norm : (s.re - 1 / 2) * Real.log ‖s‖ ≤
      B * Real.log (B + 1) + (s.re - 1 / 2) * Real.log (1 + |s.im|) := by
    have hnorm_le : ‖s‖ ≤ (B + 1) * (1 + |s.im|) := by
      have htri : ‖s‖ ≤ |s.re| + |s.im| := by
        simpa [Complex.norm_real] using Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg hre_pos.le] at htri; nlinarith [abs_nonneg s.im]
    have hlog_le : Real.log ‖s‖ ≤ Real.log (B + 1) + Real.log (1 + |s.im|) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by linarith) hnorm_le
    have hlogB : 0 ≤ Real.log (B + 1) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ s.re - 1 / 2)]
  have hexp_bound : ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ ≤
      Real.exp C₁ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
    have hcos_b : ‖Complex.cos (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
      convert norm_cos_le_exp_abs_im (Real.pi * s / 2) using 2
      simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, abs_mul, abs_div,
        abs_of_pos Real.pi_pos]
    have hexp := Real.exp_le_exp.mpr (show Real.log ‖Complex.Gamma s‖ + Real.pi * |s.im| / 2 ≤
        C₁ + (s.re - 1 / 2) * Real.log (1 + |s.im|) by simp only [C₁]; linarith)
    rw [Real.exp_add, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre_pos)),
      mul_comm (s.re - 1 / 2), ← Real.rpow_def_of_pos (by positivity : 0 < 1 + |s.im|)] at hexp
    exact (mul_le_mul_of_nonneg_left hcos_b (norm_nonneg _)).trans hexp
  have hpow2pi : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ ≤ (2 * Real.pi) ^ (-1 / 2 : ℝ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.two_pi_pos, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  calc ‖2 * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * Complex.cos (Real.pi * s / 2)‖
      = 2 * ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ *
          (‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]; ring
    _ ≤ 2 * (2 * Real.pi) ^ (-1 / 2 : ℝ) * (Real.exp C₁ * (1 + |s.im|) ^ (s.re - 1 / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow2pi (by norm_num)) hexp_bound
          (by positivity) (by positivity)
    _ = 2 * (2 * Real.pi) ^ (-1 / 2 : ℝ) * Real.exp C₁ * (1 + |s.im|) ^ (s.re - 1 / 2) := by ring

private lemma exists_norm_riemannZeta_le_on_strip {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, -δ ≤ w.re → w.re ≤ 1 + δ →
      ‖((w - 1) * _root_.riemannZeta₀ w + 1) / (w + 2)‖ ≤ C * (1 + ‖w‖) ^ 3 := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_bernoulliFun 2
  let C : ℝ := 1 + 1 + 1 / 2 + 1 / 12 + M₂
  refine ⟨C + 1, by positivity, fun w hw1 _ ↦ ?_⟩
  have hw2_norm : (3 / 2 : ℝ) ≤ ‖w + 2‖ :=
    (by simp; linarith : (3 / 2 : ℝ) ≤ (w + 2).re).trans (Complex.re_le_norm _)
  by_cases hw_eq : w = 1
  · subst hw_eq; rw [show ‖((1 - 1) * _root_.riemannZeta₀ 1 + 1 : ℂ) / (1 + 2)‖ = 1 / 3 by norm_num]
    have hC1 : 1 ≤ C + 1 := by simp only [C]; linarith
    have hnorm1 : 1 ≤ (1 + ‖(1 : ℂ)‖) ^ 3 := by norm_num
    nlinarith
  · have hF : (w - 1) * _root_.riemannZeta₀ w + 1 = (w - 1) * riemannZeta w := by
      rw [riemannZeta_eq_inv_sub_add hw_eq]; field_simp [sub_ne_zero.mpr hw_eq]; ring
    have hem := zeta_eulerMaclaurin_continuation (N := 1) (m := 2) (le_refl 1) (by decide)
      (by push_cast; linarith : (1 - (2 : ℕ) : ℝ) < w.re) hw_eq
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
      show (2 - 1 : ℕ) = 1 by decide, Finset.range_one, Finset.prod_singleton,
      show (1 + 1 : ℕ) = 2 by decide, Nat.factorial_two, Nat.cast_ofNat, bernoulli_two,
      Rat.cast_inv, Rat.cast_ofNat, Finset.prod_range_succ, Nat.cast_zero, add_zero] at hem
    have hmul : (w - 1) * riemannZeta w = (w - 1) + 1 - (1 / 2 : ℂ) * (w - 1) +
        (w - 1) * ((1 / 6 : ℂ) / 2 * w) - (w - 1) * ((1 / 2 : ℂ) * (w * (w + 1)) *
        ∫ x in Set.Ioi (1 : ℝ),
          ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 2))) := by
      rw [hem]; field_simp [sub_ne_zero.mpr hw_eq]
    have hint_le : ‖∫ x in Set.Ioi (1 : ℝ),
        ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 2))‖ ≤ M₂ * 2 := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hioi : IntegrableOn (fun x : ℝ ↦
          ‖((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 2))‖)
          (Set.Ioi (1 : ℝ)) := by
        refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
          zero_lt_one).const_mul M₂).mono' ?_ ?_
        · refine (((measurable_bernoulliFun_fract 2).aestronglyMeasurable).mul
            (ContinuousOn.aestronglyMeasurable (fun x hx ↦
              (continuousAt_ofReal_cpow x (lt_trans zero_lt_one hx)
                (-(w + 2))).continuousWithinAt) measurableSet_Ioi)).norm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hxpos : 0 < x := lt_trans zero_lt_one hx
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.neg_re, Complex.add_re,
            Complex.re_ofNat]
          exact mul_le_mul (hM₂ x)
            (Real.rpow_le_rpow_of_exponent_le hx.le (by simp; linarith))
            (Real.rpow_nonneg hxpos.le _) hM₂_nn
      calc ∫ x in Set.Ioi (1 : ℝ),
            ‖((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 2))‖
          ≤ ∫ x in Set.Ioi (1 : ℝ), M₂ * x ^ (-(3 / 2 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hioi
              ((integrableOn_Ioi_rpow_of_lt
                (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul _)
              measurableSet_Ioi fun x hx ↦ by
                have hxpos : 0 < x := lt_trans zero_lt_one hx
                rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.neg_re,
                  Complex.add_re, Complex.re_ofNat]
                exact mul_le_mul (hM₂ x)
                  (Real.rpow_le_rpow_of_exponent_le hx.le (by simp; linarith))
                  (Real.rpow_nonneg hxpos.le _) hM₂_nn
        _ = M₂ * 2 := by
            rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_neg_one (by norm_num)]; norm_num
    have h1w : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hw_m1 : ‖w - 1‖ ≤ 1 + ‖w‖ := (norm_sub_le w 1).trans (by rw [norm_one]; linarith)
    have hw_p1 : ‖w + 1‖ ≤ 1 + ‖w‖ := (norm_add_le w 1).trans (by rw [norm_one]; linarith)
    have ht1 : ‖w - 1‖ ≤ (1 + ‖w‖) ^ 3 := hw_m1.trans (le_self_pow₀ h1w (by omega))
    have ht2 : ‖(1 / 2 : ℂ) * (w - 1)‖ ≤ (1 / 2) * (1 + ‖w‖) ^ 3 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left ht1 (by norm_num)
    have ht3 : ‖(w - 1) * ((1 / 6 : ℂ) / 2 * w)‖ ≤ (1 / 12) * (1 + ‖w‖) ^ 3 := by
      rw [norm_mul, norm_mul, show ‖(1 / 6 : ℂ) / 2‖ = 1 / 12 by norm_num]
      nlinarith [pow_le_pow_right₀ h1w (by omega : 2 ≤ 3), show ‖w‖ ≤ 1 + ‖w‖ by linarith]
    have ht4 : ‖(w - 1) * ((1 / 2 : ℂ) * (w * (w + 1)) * ∫ x in Set.Ioi (1 : ℝ),
        ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 2)))‖ ≤ M₂ * (1 + ‖w‖) ^ 3 := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      calc ‖w - 1‖ * (1 / 2 * (‖w‖ * ‖w + 1‖) * ‖∫ x in Set.Ioi (1 : ℝ),
            ((bernoulliFun 2 (Int.fract x) : ℝ) : ℂ) * (x : ℂ) ^ (-(w + 2))‖)
          ≤ (1 + ‖w‖) * (1 / 2 * ((1 + ‖w‖) * (1 + ‖w‖)) * (M₂ * 2)) := by gcongr; linarith
        _ = M₂ * (1 + ‖w‖) ^ 3 := by ring
    have hnum_le : ‖(w - 1) * riemannZeta w‖ ≤ C * (1 + ‖w‖) ^ 3 := by
      rw [hmul]
      have h1_p : ‖(1 : ℂ)‖ ≤ (1 + ‖w‖) ^ 3 := by simpa only [norm_one] using one_le_pow₀ h1w
      have h5 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ht1 h1_p)) ht2)) ht3)) ht4)
      simpa only [C] using h5.trans_eq (by ring)
    rw [hF, norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hw2_norm).trans
      ((div_le_self (norm_nonneg _) (by norm_num)).trans (hnum_le.trans (by gcongr; linarith)))

/-- Phragmén--Lindelöf vertical-strip convexity bound for $\zeta(s)$: for every $\varepsilon > 0$,
there exists $C > 0$ such that $|\zeta(\sigma + i t)| \le C (1 + |t|)^{(1 - \sigma)/2 +
\varepsilon}$ for all $\sigma \in [0, 1]$ and $t \in \mathbb{R}$ with $|t| \ge 1$. -/
theorem zeta_verticalStrip_convexityBound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ ((1 - σ) / 2 + ε) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ0 : 0 < δ := lt_min hε (by norm_num); have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨Cχ, hCχ, hchi⟩ := exists_norm_chi_factor_le (B := 3 / 2) (by norm_num)
  obtain ⟨Cs, hCs, hstrip⟩ := exists_norm_riemannZeta_le_on_strip hδ0 hδ1
  let C_R : ℝ := (1 + 1 / δ) * Real.exp ((1 + δ) ^ 2)
  let C_L0 : ℝ := Cχ * (1 + 1 / δ) * Real.exp (δ ^ 2 + 1 / 4)
  refine ⟨4 * max 1 C_L0 * max 1 C_R, by positivity, fun σ hσ t₀ ht₀ ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦
    ((w - 1) * _root_.riemannZeta₀ w + 1) / (w + 2) * Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)
  have hg_eq : ∀ {w : ℂ}, w ≠ 1 → g w = ((w - 1) / (w + 2)) * riemannZeta w *
      Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2) := fun {w} hw1 ↦ by
    simp only [g, riemannZeta_eq_inv_sub_add hw1]; field_simp [sub_ne_zero.mpr hw1]; ring
  have hquot : ∀ {w : ℂ}, -1 / 2 ≤ w.re → ‖(w - 1) / (w + 2)‖ ≤ 1 := fun {w} hw ↦ by
    have hw2_pos : 0 < ‖w + 2‖ := lt_of_lt_of_le (by norm_num)
      ((by simp; linarith : (3 / 2 : ℝ) ≤ (w + 2).re).trans (Complex.re_le_norm _))
    rw [norm_div, div_le_one hw2_pos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, add_zero]; nlinarith
  have hexp_sq : ∀ w : ℂ, ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ =
      Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) := fun w ↦ by
    rw [Complex.norm_exp, sq, Complex.mul_re]; simp; ring_nf
  have hg_diff_open : DifferentiableOn ℂ g {w : ℂ | -1 < w.re} :=
    (((((differentiable_id.sub (differentiable_const 1)).mul differentiable_riemannZeta₀).add
      (differentiable_const 1)).differentiableOn.div
      (differentiableOn_id.add (differentiableOn_const 2)) fun w hw h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre; linarith [show -1 < w.re from hw]).mul
      ((Complex.differentiable_exp.comp
        ((differentiable_id.sub (differentiable_const _)).pow 2)).differentiableOn))
  have hg_diff : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ)) :=
    ⟨hg_diff_open.mono (fun w hw ↦ by change -1 < w.re; linarith [hw.1]),
      hg_diff_open.continuousOn.mono (((IsClosed.closure_subset_iff
        (isClosed_Icc.preimage Complex.continuous_re)).mpr
        (Set.preimage_mono Set.Ioo_subset_Icc_self)).trans fun w hw ↦ by
          change -1 < w.re; linarith [hw.1])⟩
  have hg_exp : ∃ A B : ℝ, g =O[Bornology.cobounded ℂ ⊓
      Filter.principal (Complex.re ⁻¹' Set.Ioo (-δ) (1 + δ))] fun w ↦ Real.exp (B * ‖w‖ ^ A) := by
    refine ⟨1, 3, Asymptotics.IsBigO.of_bound (Cs * Real.exp ((1 + δ) ^ 2)) ?_⟩
    rw [Filter.eventually_inf_principal]; refine Eventually.of_forall fun w hw ↦ ?_
    have h1 := hstrip w hw.1.le hw.2.le
    have h2 : (1 + ‖w‖) ^ 3 ≤ Real.exp (3 * ‖w‖) :=
      calc (1 + ‖w‖) ^ 3 ≤ (Real.exp ‖w‖) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖w‖]) 3
        _ = Real.exp ((3 : ℕ) * ‖w‖) := (Real.exp_nat_mul ‖w‖ 3).symm
        _ = Real.exp (3 * ‖w‖) := by norm_num
    have h3 : ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ ≤ Real.exp ((1 + δ) ^ 2) := by
      rw [hexp_sq]; exact Real.exp_le_exp.mpr (by nlinarith [hw.1, hw.2, hδ0, sq_nonneg (w.im -
        t₀)])
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    dsimp only [g]
    calc ‖((w - 1) * _root_.riemannZeta₀ w + 1) / (w + 2) *
            Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖
        ≤ Cs * (1 + ‖w‖) ^ 3 * ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ :=
          (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      _ ≤ Cs * Real.exp (3 * ‖w‖) * Real.exp ((1 + δ) ^ 2) := by gcongr
      _ = Cs * Real.exp ((1 + δ) ^ 2) * Real.exp (3 * ‖w‖) := by ring
  have hg_left : ∀ w : ℂ, w.re = -δ → ‖g w‖ ≤ C_L0 * (1 + |t₀|) ^ (1 / 2 + δ) := fun w hw ↦ by
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw; linarith
    let v : ℂ := 1 - w; have hv_re : v.re = 1 + δ := by simp [v, hw]
    have hfe : riemannZeta w = 2 * (2 * Real.pi : ℂ) ^ (-v) * Complex.Gamma v *
        Complex.cos (Real.pi * v / 2) * riemannZeta v := by
      simpa [v] using riemannZeta_one_sub (s := v)
        (fun n h ↦ by have hre := congrArg Complex.re h; simp [hv_re] at hre
                      linarith [show (0 : ℝ) ≤ n by positivity])
        (fun h ↦ by have hre := congrArg Complex.re h; simp [hv_re] at hre; linarith)
    have hchi_b := hchi v (by linarith) (by linarith)
    have hzeta_v : ‖riemannZeta v‖ ≤ 1 + 1 / δ := by
      simpa [hv_re] using norm_riemannZeta_le_one_add_inv (by linarith : 1 < v.re)
    have hexp_b : (1 + |w.im|) ^ (1 / 2 + δ) * ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ ≤
        (1 + |t₀|) ^ (1 / 2 + δ) * Real.exp (δ ^ 2 + 1 / 4) := by
      have htri : 1 + |w.im| ≤ (1 + |t₀|) * (1 + |w.im - t₀|) := by
        have := abs_add_le t₀ (w.im -
          t₀); simp at this; nlinarith [abs_nonneg t₀, abs_nonneg (w.im - t₀)]
      have h1 : (1 + |w.im - t₀|) ^ (1 / 2 + δ) ≤ Real.exp |w.im - t₀| :=
        (Real.rpow_le_rpow_of_exponent_le (y := 1 / 2 + δ) (z := 1)
          (by linarith [abs_nonneg (w.im - t₀)]) (by linarith)).trans
          (by rw [Real.rpow_one]; linarith [Real.add_one_le_exp |w.im - t₀|])
      have hpow_le : (1 + |w.im|) ^ (1 / 2 + δ) ≤ (1 + |t₀|) ^ (1 / 2 + δ) * Real.exp |w.im - t₀| :=
        (Real.rpow_le_rpow (by positivity) htri (by positivity)).trans
          (by rw [Real.mul_rpow (by positivity) (by positivity)]
              exact mul_le_mul_of_nonneg_left h1 (by positivity))
      have hquad : |w.im - t₀| + (δ ^ 2 - (w.im - t₀) ^ 2) ≤ δ ^ 2 + 1 / 4 := by
        nlinarith [sq_nonneg (|w.im - t₀| - 1 / 2), sq_abs (w.im - t₀)]
      rw [hexp_sq, hw, neg_sq]
      calc (1 + |w.im|) ^ (1 / 2 + δ) * Real.exp (δ ^ 2 - (w.im - t₀) ^ 2)
          ≤ (1 + |t₀|) ^ (1 / 2 + δ) * Real.exp (|w.im - t₀| + (δ ^ 2 - (w.im - t₀) ^ 2)) := by
            rw [Real.exp_add,
              ← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        _ ≤ (1 + |t₀|) ^ (1 / 2 + δ) * Real.exp (δ ^ 2 + 1 / 4) := by gcongr
    rw [hg_eq hw_ne1, norm_mul, norm_mul, hfe, norm_mul]
    rw [hv_re, show 1 + δ - 1 / 2 = 1 / 2 + δ by ring, show |v.im| = |w.im| by simp [v, abs_neg]]
      at hchi_b
    have hq := hquot (by linarith : -1 / 2 ≤ w.re)
    calc ‖(w - 1) / (w + 2)‖ * (‖2 * (2 * ↑Real.pi) ^ (-v) * Gamma v * cos (↑Real.pi * v / 2)‖ *
          ‖riemannZeta v‖) * ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖
        ≤ 1 * ((Cχ * (1 + |w.im|) ^ (1 / 2 + δ)) * (1 + 1 / δ)) *
            ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ := by gcongr
      _ = Cχ * (1 + 1 / δ) * ((1 + |w.im|) ^ (1 / 2 + δ) *
            ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖) := by ring
      _ ≤ Cχ * (1 + 1 / δ) * ((1 + |t₀|) ^ (1 / 2 + δ) * Real.exp (δ ^ 2 + 1 / 4)) := by gcongr
      _ = C_L0 * (1 + |t₀|) ^ (1 / 2 + δ) := by simp only [C_L0]; ring
  have hg_right : ∀ w : ℂ, w.re = 1 + δ → ‖g w‖ ≤ C_R := fun w hw ↦ by
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw; linarith
    have hq := hquot (by linarith : -1 / 2 ≤ w.re)
    have hz : ‖riemannZeta w‖ ≤ 1 + 1 / δ :=
      (norm_riemannZeta_le_one_add_inv (by linarith)).trans_eq (by rw [hw, add_sub_cancel_left])
    have hexp : ‖Complex.exp ((w - (t₀ : ℂ) * Complex.I) ^ 2)‖ ≤ Real.exp ((1 + δ) ^ 2) := by
      rw [hexp_sq, hw]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
    rw [hg_eq hw_ne1, norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul hq hz (norm_nonneg _)
      (by norm_num)) hexp (norm_nonneg _) (by positivity)).trans_eq (by simp [C_R])
  let z : ℂ := (σ : ℂ) + (t₀ : ℂ) * Complex.I; have hz_re : z.re = σ := by simp [z]
  have hinterp := TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow (z := z)
    (by linarith : -δ < 1 + δ) hg_diff hg_exp hg_left hg_right
    (by rw [hz_re]; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have hθ0 : 0 ≤ (z.re - -δ) / (1 + δ - -δ) :=
    div_nonneg (by rw [hz_re]; linarith [hσ.1]) (by linarith)
  have hθ1 : (z.re - -δ) / (1 + δ - -δ) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by rw [hz_re]; linarith [hσ.2])
  have hz_ne1 : z ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp [z] at this; linarith [show |t₀| = 0 by simp [this]]
  have hg_at_z : ‖riemannZeta z‖ ≤ 4 * ‖g z‖ := by
    have hz2_pos : 0 < ‖z + 2‖ := lt_of_lt_of_le (by norm_num)
      ((by simp [z]; linarith [hσ.1] : (2 : ℝ) ≤ (z + 2).re).trans (Complex.re_le_norm _))
    have hq_lb : (1 / 4 : ℝ) ≤ ‖(z - 1) / (z + 2)‖ := by
      have hnum : |t₀| ≤ ‖z - 1‖ := by simpa [z] using Complex.abs_im_le_norm (z - 1)
      have hden : ‖z + 2‖ ≤ 4 * |t₀| := by
        have htri := (norm_add_le z 2).trans
          (add_le_add (norm_add_le (σ : ℂ) ((t₀ : ℂ) * Complex.I)) le_rfl)
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ.1, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_ofNat] at htri; linarith [hσ.2]
      rw [norm_div, le_div_iff₀ hz2_pos]; nlinarith
    have hexp_ge : 1 ≤ ‖Complex.exp ((z - (t₀ : ℂ) * Complex.I) ^ 2)‖ := by
      rw [hexp_sq, hz_re]
      have hz_im : z.im = t₀ := by simp [z]
      rw [hz_im, sub_self, zero_pow two_ne_zero, sub_zero, Real.one_le_exp_iff]
      exact sq_nonneg σ
    rw [hg_eq hz_ne1, norm_mul, norm_mul]
    calc ‖riemannZeta z‖ = 4 * ((1 / 4 : ℝ) * ‖riemannZeta z‖ * 1) := by ring
      _ ≤ 4 * (‖(z - 1) / (z + 2)‖ * ‖riemannZeta z‖ *
          ‖Complex.exp ((z - (t₀ : ℂ) * Complex.I) ^ 2)‖) := by gcongr
  have hpow_exp : (1 + |t₀|) ^ ((1 / 2 + δ) * (1 - (z.re - -δ) / (1 + δ - -δ))) ≤
      (1 + |t₀|) ^ ((1 - σ) / 2 + ε) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t₀]) ?_
    have hid : (1 / 2 + δ) * (1 - (σ - -δ) / (1 + δ - -δ)) = (1 - σ) / 2 + δ / 2 := by
      rw [show (1 + δ - -δ : ℝ) = 1 + 2 * δ by ring]
      field_simp [show (1 + 2 * δ : ℝ) ≠ 0 by linarith]; ring
    rw [hz_re, hid]; linarith
  have hC_bound : (C_L0 * (1 + |t₀|) ^ (1 / 2 + δ)) ^ (1 - (z.re - -δ) / (1 + δ - -δ)) *
      C_R ^ ((z.re - -δ) / (1 + δ - -δ)) ≤
        (max 1 C_L0 * max 1 C_R) * (1 + |t₀|) ^ ((1 - σ) / 2 + ε) := by
    have h1 := (Real.rpow_le_rpow (by positivity) (le_max_right 1 C_L0) (sub_nonneg.mpr hθ1)).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C_L0)
        (sub_le_self _ hθ0)).trans_eq (Real.rpow_one _))
    have h2 := (Real.rpow_le_rpow (by positivity) (le_max_right 1 C_R) hθ0).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C_R) hθ1).trans_eq (Real.rpow_one _))
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    exact (mul_le_mul (mul_le_mul h1 hpow_exp (by positivity) (by positivity)) h2
      (by positivity) (by positivity)).trans_eq (by ring)
  exact hg_at_z.trans ((mul_le_mul_of_nonneg_left (hinterp.trans hC_bound) (by norm_num)).trans_eq
    (by ring))

/-- Critical-line specialization of the convexity bound:
$|\zeta(1/2 + i t)| \le C (1 + |t|)^{1/4 + \varepsilon}$ for $|t| \ge 1$. -/
theorem zeta_criticalLine_convexityBound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (1 / 4 + ε) := by
  obtain ⟨C, hC, h⟩ := zeta_verticalStrip_convexityBound hε
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  convert h (1 / 2) ⟨by norm_num, by norm_num⟩ t ht using 2 <;> norm_num

end NumberTheory.SelbergStieltjesApery
