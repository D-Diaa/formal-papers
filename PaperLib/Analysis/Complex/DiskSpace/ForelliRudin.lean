/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.Complex.DiskSpace.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Forelli--Rudin Hypergeometric Identity and Radial Supremum-Mean Bergman Inequality

Establishes two foundational analytic results for weighted Bergman analysis on `ball (0 : ℂ) 1`:

1. **Liu's Forelli--Rudin exact hypergeometric identity**: for `a : ℝ`, `t > -1`, and
   `η ∈ Metric.ball (0 : ℂ) 1`, proves integrability and exact evaluations against
   `Complex.diskAreaMeasure` and `Complex.weightedDiskAreaMeasure t` in terms of
   `ordinaryHypergeometric a a (2 + t) (‖η‖ ^ 2)`.
2. **Radial supremum-mean weighted Bergman inequality (Galanopoulos--Girela--Peláez--Siskakis)**:
   defines `Complex.circleSupNorm f r` with its full API, proves the interior ball sub-mean-value
   inequality for all `0 < p`, and deduces via dyadic covering (`overlap ≤ 2`) that for `0 < p`
   and `α > -1` there exists `C > 0` bounding
   `∫ r in Ioo 0 1, circleSupNorm f r ^ p * (1 - r) ^ (α + 1)` by
   `C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α`, plus the `DiskWeightedBergmanSpace` version.
3. **Special-value evaluations**: evaluations at `η = 0`, `a = 0`, `a = -1`, and monomials.

## Main declarations

* `Complex.integrable_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow`,
  `Complex.integrable_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_rpow`,
  `Complex.integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow`,
  `Complex.integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_rpow`.
* `Complex.circleSupNorm`, `Complex.circleSupNorm_def`, `Complex.circleSupNorm_nonneg`,
  `Complex.circleSupNorm_zero`, `Complex.circleSupNorm_of_neg`, `Complex.circleSupNorm_fun_zero`,
  `Complex.circleSupNorm_neg`, `Complex.circleSupNorm_const`,
  `Complex.norm_apply_le_circleSupNorm`, `Complex.exists_mem_sphere_norm_eq_circleSupNorm`,
  `Complex.circleSupNorm_le_of_forall_mem_sphere`,
  `Complex.circleSupNorm_mono_of_differentiableOn`, `Complex.continuousOn_circleSupNorm`,
  `Complex.aestronglyMeasurable_circleSupNorm_Ioo`,
  `Complex.measurable_indicator_circleSupNorm_Ioo`.
* `Complex.norm_rpow_le_inv_mul_setIntegral_ball`,
  `Complex.exists_integral_circleSupNorm_rpow_mul_one_sub_rpow_le`,
  `Complex.DiskWeightedBergmanSpace.exists_integral_circleSupNorm_rpow_mul_one_sub_rpow_le`.
* `Complex.integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_zero`,
  `Complex.integral_weightedDiskAreaMeasure_norm_sub_conj_mul_zero`,
  `Complex.integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_zero_param`,
  `Complex.integral_weightedDiskAreaMeasure_norm_sub_conj_mul_zero_param`,
  `Complex.integral_weightedDiskAreaMeasure_norm_sub_conj_mul_neg_two_half`,
  `Complex.circleSupNorm_pow`, `Complex.circleSupNorm_monomial`,
  `Complex.integral_circleSupNorm_monomial_zero_rpow`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

/-! ### 1. Liu's Forelli--Rudin Exact Hypergeometric Identity -/

section ForelliRudinHypergeometric

private lemma one_sub_conj_mul_ne_zero {ζ η : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1)
    (hη : η ∈ ball (0 : ℂ) 1) : 1 - starRingEnd ℂ ζ * η ≠ 0 := by
  have hmul : ‖starRingEnd ℂ ζ * η‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg ζ, norm_nonneg η, mem_ball_zero_iff.mp hζ, mem_ball_zero_iff.mp hη]
  intro h0; rw [(sub_eq_zero.mp h0).symm, norm_one] at hmul; exact lt_irrefl 1 hmul

private lemma one_sub_mul_conj_ne_zero {ζ η : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1)
    (hη : η ∈ ball (0 : ℂ) 1) : 1 - ζ * starRingEnd ℂ η ≠ 0 := by
  rw [← show starRingEnd ℂ (1 - starRingEnd ℂ ζ * η) = 1 - ζ * starRingEnd ℂ η by
    simp [mul_comm]]
  intro h0; exact one_sub_conj_mul_ne_zero hζ hη
    (RingHom.injective (starRingEnd ℂ) (by simpa using h0))

private lemma norm_pow_mul_star_pow_le_one {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (m n : ℕ) :
    ‖ζ ^ m * star (ζ ^ n)‖ ≤ 1 := by
  rw [norm_mul, norm_star, norm_pow, norm_pow]
  have hm1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hζ).le (n := m)
  have hn1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hζ).le (n := n)
  nlinarith [pow_nonneg (norm_nonneg ζ) m, pow_nonneg (norm_nonneg ζ) n]

private lemma neg_one_pow_mul_ringChoose_neg_complex (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-a) n = (ascPochhammer ℂ n).eval a / (Nat.factorial n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-a) (n + 1) =
        Ring.choose (-a) n * (-a - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-a) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * (-hchoose) + (a + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (Nat.factorial n : ℂ) * w ^ n)
      ((1 - w) ^ (-a)) := by
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw)
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-a) n),
    neg_one_pow_mul_ringChoose_neg_complex]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (Nat.factorial n : ℂ) * z ^ n‖) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a 1 1)
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries ℂ a (1 : ℂ) (1 : ℂ)).summable_norm_apply hmem).congr
    fun n ↦ ?_
  have hn_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ascPochhammer_eval_one]
  congr 1; field_simp [hn_ne]

private lemma ascPochhammer_eval_ofReal (n : ℕ) (a : ℝ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring

private lemma circleAverage_pow_mul_star_pow_of_ne (r : ℝ) {m n : ℕ} (hmn : m ≠ n) :
    Real.circleAverage (fun ζ : ℂ ↦ ζ ^ m * star (ζ ^ n)) 0 r = 0 := by
  rw [Real.circleAverage_def]
  have hpt : ∀ θ : ℝ, circleMap 0 r θ ^ m * star (circleMap 0 r θ ^ n) =
      ((r ^ (m + n) : ℝ) : ℂ) *
        Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * (θ * Complex.I)) := fun θ ↦ by
    have hstar_r : star (r : ℂ) = (r : ℂ) := by simp
    have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, hstar_r, hexp]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show ((r : ℂ) ^ m * Complex.exp (m * (θ * Complex.I))) *
          ((r : ℂ) ^ n * Complex.exp (n * -(θ * Complex.I))) =
        ((r : ℂ) ^ m * (r : ℂ) ^ n) *
          (Complex.exp (m * (θ * Complex.I)) * Complex.exp (n * -(θ * Complex.I))) by ring,
      ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]; congr 2; push_cast; ring
  have hne : ((m : ℤ) - (n : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (by exact_mod_cast hmn : (m : ℤ) ≠ n))
      Complex.I_ne_zero
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * (θ * Complex.I)) = 0 := by
    rw [show (fun θ : ℝ ↦ Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * (θ * Complex.I))) =
        fun θ : ℝ ↦ Complex.exp ((((m : ℤ) - (n : ℤ) : ℂ) * Complex.I) * θ) from
        funext fun θ ↦ by congr 1; ring, integral_exp_mul_complex hne,
      show Complex.exp (((m : ℤ) - (n : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
        rw [show ((m : ℤ) - (n : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I],
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
  simp_rw [hpt, intervalIntegral.integral_const_mul, hint0, mul_zero, smul_zero]

private lemma integral_pow_mul_star_pow_weightedDiskAreaMeasure {t : ℝ} (ht : -1 < t)
    (m n : ℕ) :
    ∫ ζ : ℂ, ζ ^ m * star (ζ ^ n) ∂weightedDiskAreaMeasure t =
      if m = n then
        ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) / Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ)
      else 0 := by
  let _ : Fact (-1 < t) := ⟨ht⟩; let _ : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have hcongr : ∫ ζ : ℂ, ζ ^ m * star (ζ ^ m) ∂weightedDiskAreaMeasure t =
        ∫ ζ : ℂ, ((‖DiskWeightedBergmanSpace.monomial 2 t m ζ‖ ^ (2 : ℝ) : ℝ) : ℂ)
          ∂weightedDiskAreaMeasure t :=
      integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure t).mono fun ζ hζ ↦ by
        dsimp only; rw [DiskWeightedBergmanSpace.monomial_apply_of_mem 2 t m hζ, Real.rpow_two,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow])
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (DiskWeightedBergmanSpace.monomial 2 t m).integrable_norm_rpow
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcongr, hcomm, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral,
      DiskWeightedBergmanSpace.norm_monomial_rpow,
      show (m : ℝ) * 2 / 2 + 1 = (m : ℝ) + 1 by ring,
      show (m : ℝ) * 2 / 2 + t + 2 = (m : ℝ) + t + 2 by ring]
  · simp only [hmn, ↓reduceIte]
    have hint : Integrable (fun ζ : ℂ ↦ ζ ^ m * star (ζ ^ n)) (weightedDiskAreaMeasure t) :=
      (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
          ((continuous_pow m).mul (continuous_star.comp (continuous_pow n))).continuousOn)
        ((ae_mem_ball_weightedDiskAreaMeasure t).mono fun _ hζ ↦
          norm_pow_mul_star_pow_le_one hζ m n)
    rw [integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint]
    exact setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ by
      rw [circleAverage_pow_mul_star_pow_of_ne r hmn, smul_zero]

/-- Integrability of `ζ ↦ ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a))` against
`Complex.weightedDiskAreaMeasure t` for `a : ℝ`, `-1 < t`, and `η ∈ Metric.ball (0 : ℂ) 1`. -/
theorem integrable_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow (a : ℝ) {t : ℝ} (ht : -1 < t)
    {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ : ℂ ↦ ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a)))
      (weightedDiskAreaMeasure t) := by
  let _ : Fact (-1 < t) := ⟨ht⟩
  have hcont : ContinuousOn (fun ζ : ℂ ↦ ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a)))
      (ball (0 : ℂ) 1) :=
    ((continuous_const.sub ((continuous_conj.comp continuous_id).mul
      continuous_const)).norm.continuousOn).rpow_const fun ζ hζ ↦
        Or.inl (norm_ne_zero_iff.mpr (one_sub_conj_mul_ne_zero hζ hη))
  refine (integrable_const (max ((1 - ‖η‖) ^ (-(2 * a))) ((1 + ‖η‖) ^ (-(2 * a))))).mono'
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hcont) ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure t] with ζ hζ
  have h2 : ‖starRingEnd ℂ ζ * η‖ ≤ ‖η‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg η) (mem_ball_zero_iff.mp hζ).le
  have hlo : 1 - ‖η‖ ≤ ‖1 - starRingEnd ℂ ζ * η‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ ζ * η); rw [norm_one] at h1; linarith
  have hhi : ‖1 - starRingEnd ℂ ζ * η‖ ≤ 1 + ‖η‖ :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases le_total (-(2 * a)) 0 with ha | ha
  · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (mem_ball_zero_iff.mp hη)) hlo ha).trans
      (le_max_left _ _)
  · exact (Real.rpow_le_rpow (norm_nonneg _) hhi ha).trans (le_max_right _ _)

/-- Integrability of `ζ ↦ (1 - ‖ζ‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ ζ * η‖ ^ (2 * a)` against
`Complex.diskAreaMeasure` for `a : ℝ`, `-1 < t`, and `η ∈ Metric.ball (0 : ℂ) 1`. -/
theorem integrable_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_rpow (a : ℝ) {t : ℝ} (ht : -1 < t)
    {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    Integrable (fun ζ : ℂ ↦ (1 - ‖ζ‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ ζ * η‖ ^ (2 * a))
      diskAreaMeasure :=
  (integrable_weightedDiskAreaMeasure_iff.mp
    (integrable_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a ht hη)).congr
      (ae_mem_ball_diskAreaMeasure.mono fun ζ _ ↦ by
        dsimp only; rw [smul_eq_mul, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv])

private lemma integral_powerSeries_mul_star_weightedDiskAreaMeasure {t : ℝ} (ht : -1 < t)
    {c : ℕ → ℂ} {g : ℂ → ℂ} (hc_sum : Summable (fun n : ℕ ↦ ‖c n‖))
    (hg_cont : ContinuousOn g (ball (0 : ℂ) 1))
    (hg_sum : ∀ ζ ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * ζ ^ n) (g ζ)) :
    Integrable (fun ζ ↦ g ζ * star (g ζ)) (weightedDiskAreaMeasure t) ∧
      ∫ ζ, g ζ * star (g ζ) ∂weightedDiskAreaMeasure t =
        ∑' m : ℕ, c m * star (c m) *
          ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
            Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ) := by
  let _ : Fact (-1 < t) := ⟨ht⟩; let μ : Measure ℂ := weightedDiskAreaMeasure t
  have hg_bound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ ∑' n : ℕ, ‖c n‖ := fun ζ hζ ↦ by
    have hs : Summable (fun n : ℕ ↦ ‖c n * ζ ^ n‖) :=
      hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hζ).le)
    rw [← (hg_sum ζ hζ).tsum_eq]
    refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n ↦ ?_) hc_sum)
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hζ).le)
  have hg_meas := aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn (α := t) hg_cont
  let F : ℕ → ℂ → ℂ := fun m ζ ↦ c m * (ζ ^ m * star (g ζ))
  have hF_bd : ∀ m, ∀ᵐ ζ ∂μ, ‖F m ζ‖ ≤ ‖c m‖ * ∑' n : ℕ, ‖c n‖ := fun m ↦
    (ae_mem_ball_weightedDiskAreaMeasure t).mono fun ζ hζ ↦ by
      simp only [F, norm_mul, Complex.star_def, Complex.norm_conj, norm_pow]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hζ).le)).trans (hg_bound ζ hζ))
        (norm_nonneg _)
  have hF_int : ∀ m, Integrable (F m) μ := fun m ↦ (integrable_const _).mono'
    (measurable_const.aestronglyMeasurable.mul
      (((continuous_pow m).measurable.aestronglyMeasurable).mul
        (continuous_star.comp_aestronglyMeasurable hg_meas))) (hF_bd m)
  have hF_sum : Summable (fun m : ℕ ↦ ∫ ζ, ‖F m ζ‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦
      (integral_mono_ae (hF_int m).norm (integrable_const _) (hF_bd m)).trans_eq
        (by rw [integral_const, smul_eq_mul]; ring))
      (hc_sum.mul_right (μ.real univ * ∑' n : ℕ, ‖c n‖))
  have hinner_eq : ∀ m : ℕ, ∫ ζ, F m ζ ∂μ = c m * star (c m) *
      ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
        Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ) := fun m ↦ by
    let G : ℕ → ℂ → ℂ := fun n ζ ↦ c m * star (c n) * (ζ ^ m * star (ζ ^ n))
    have hG_bd : ∀ n, ∀ᵐ ζ ∂μ, ‖G n ζ‖ ≤ ‖c m‖ * ‖c n‖ := fun n ↦
      (ae_mem_ball_weightedDiskAreaMeasure t).mono fun ζ hζ ↦ by
        dsimp only [G]; rw [norm_mul, norm_mul, norm_star]
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (norm_pow_mul_star_pow_le_one hζ m n)
    have hG_int : ∀ n, Integrable (G n) μ := fun n ↦
      (integrable_const (‖c m‖ * ‖c n‖)).mono' (measurable_const.aestronglyMeasurable.mul
        ((continuous_pow m).measurable.aestronglyMeasurable.mul
          (continuous_star.comp_aestronglyMeasurable
            (continuous_pow n).measurable.aestronglyMeasurable))) (hG_bd n)
    have hG_sum : Summable (fun n : ℕ ↦ ∫ ζ, ‖G n ζ‖ ∂μ) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        (integral_mono_ae (hG_int n).norm (integrable_const (‖c m‖ * ‖c n‖)) (hG_bd n)).trans_eq
          (by rw [integral_const, smul_eq_mul]; ring))
        (hc_sum.mul_left (μ.real univ * ‖c m‖))
    have hsum_G_ae : (F m : ℂ → ℂ) =ᵐ[μ] fun ζ ↦ ∑' n : ℕ, G n ζ :=
      (ae_mem_ball_weightedDiskAreaMeasure t).mono fun ζ hζ ↦ by
        have hconj := (hg_sum ζ hζ).map (starRingEnd ℂ) continuous_conj
        dsimp only [F]; rw [Complex.star_def, ← ((hconj.mul_left (ζ ^ m)).mul_left (c m)).tsum_eq]
        exact tsum_congr fun n ↦ by
          simp only [G, Complex.star_def, Function.comp_apply, map_mul]; ring
    have hG_term : ∀ n, ∫ ζ, G n ζ ∂μ = if n = m then c m * star (c m) *
        ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
          Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ) else 0 := fun n ↦ by
      dsimp only [G]
      rw [integral_const_mul, integral_pow_mul_star_pow_weightedDiskAreaMeasure ht m n]
      by_cases hnm : n = m
      · subst hnm; simp
      · simp [hnm, Ne.symm hnm]
    rw [integral_congr_ae hsum_G_ae,
      (hasSum_integral_of_summable_integral_norm hG_int hG_sum).tsum_eq.symm,
      tsum_congr hG_term, tsum_ite_eq m _]
  have hsum_F_ae : (fun ζ ↦ g ζ * star (g ζ)) =ᵐ[μ] fun ζ ↦ ∑' m : ℕ, F m ζ :=
    (ae_mem_ball_weightedDiskAreaMeasure t).mono fun ζ hζ ↦ by
      dsimp only; rw [← ((hg_sum ζ hζ).mul_right (star (g ζ))).tsum_eq]
      exact tsum_congr fun m ↦ by dsimp [F]; ring
  refine ⟨(integrable_const ((∑' n : ℕ, ‖c n‖) ^ 2)).mono'
    (hg_meas.mul (continuous_star.comp_aestronglyMeasurable hg_meas))
    ((ae_mem_ball_weightedDiskAreaMeasure t).mono fun ζ hζ ↦ by
      rw [norm_mul, norm_star, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hg_bound ζ hζ) 2),
    ?_⟩
  rw [integral_congr_ae hsum_F_ae,
    (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm]
  exact tsum_congr hinner_eq

private lemma forelliRudin_coeff_re_eq (a : ℝ) {t : ℝ} (ht : -1 < t) (η : ℂ) (m : ℕ) :
    ((((ascPochhammer ℂ m).eval (a : ℂ) / (Nat.factorial m : ℂ) * (starRingEnd ℂ η) ^ m) *
      star ((ascPochhammer ℂ m).eval (a : ℂ) / (Nat.factorial m : ℂ) * (starRingEnd ℂ η) ^ m) *
      ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
        Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ))).re =
      (1 + t)⁻¹ * (ordinaryHypergeometricCoefficient a a (2 + t) m * (‖η‖ ^ 2) ^ m) := by
  let c : ℂ := (ascPochhammer ℂ m).eval (a : ℂ) / (Nat.factorial m : ℂ) * (starRingEnd ℂ η) ^ m
  have hc_eq : c = (((ascPochhammer ℝ m).eval a / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
      (starRingEnd ℂ η) ^ m := by simp only [c, ascPochhammer_eval_ofReal]; push_cast; rfl
  have hcm_sq : (c * star c).re =
      ((ascPochhammer ℝ m).eval a) ^ 2 / (Nat.factorial m : ℝ) ^ 2 * (‖η‖ ^ 2) ^ m := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hc_eq,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_conj, mul_pow, sq_abs,
      div_pow, ← pow_mul, mul_comm m 2, pow_mul]
  change (c * star c * _).re = _
  rw [show (c * star c * ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
      Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ)).re = (c * star c).re *
      (Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) / Real.Gamma ((m : ℝ) + t + 2)) by simp,
    hcm_sq]
  have ht1 : 0 < 1 + t := by linarith
  have ht2 : 0 < 2 + t := by linarith
  have hG2t : Real.Gamma (2 + t) = (1 + t) * Real.Gamma (1 + t) := by
    rw [show (2 + t : ℝ) = (1 + t) + 1 by ring, Real.Gamma_add_one ht1.ne']
  have hGmt2 : Real.Gamma ((m : ℝ) + t + 2) =
      (ascPochhammer ℝ m).eval (2 + t) * Real.Gamma (2 + t) := by
    rw [show (m : ℝ) + t + 2 = (2 + t) + m by ring]
    exact (div_eq_iff (Real.Gamma_pos_of_pos ht2).ne').mp
      (Real.Gamma_add_nat_div_Gamma_eq (2 + t) fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.Gamma_nat_eq_factorial m, hGmt2, show t + 1 = 1 + t by ring, hG2t,
    ordinaryHypergeometricCoefficient]
  have hpoch_ne := (ascPochhammer_pos m (2 + t) ht2).ne'
  have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hpoch_ne, hfac_ne, ht1.ne', (Real.Gamma_pos_of_pos ht1).ne']

/-- **Liu's Forelli--Rudin exact hypergeometric identity (`weightedDiskAreaMeasure` form)**:
for all `a : ℝ`, `-1 < t`, and `η ∈ Metric.ball (0 : ℂ) 1`,
`∫ ζ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a)) ∂weightedDiskAreaMeasure t =`
`(1 + t)⁻¹ * ordinaryHypergeometric a a (2 + t) (‖η‖ ^ 2)`. -/
theorem integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow (a : ℝ) {t : ℝ} (ht : -1 < t)
    {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a)) ∂weightedDiskAreaMeasure t =
      (1 + t)⁻¹ * ordinaryHypergeometric a a (2 + t) (‖η‖ ^ 2) := by
  have hη1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
  let c : ℕ → ℂ :=
    fun n ↦ ((ascPochhammer ℂ n).eval (a : ℂ) / (Nat.factorial n : ℂ)) * (starRingEnd ℂ η) ^ n
  let g : ℂ → ℂ := fun ζ ↦ (1 - ζ * starRingEnd ℂ η) ^ (-(a : ℂ))
  have hc_sum := summable_norm_ascPochhammer_div_factorial_mul_pow (a : ℂ)
    (by simpa using hη1 : ‖starRingEnd ℂ η‖ < 1)
  have hg_sum : ∀ ζ ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * ζ ^ n) (g ζ) := fun ζ hζ ↦ by
    have hmul : ‖ζ * starRingEnd ℂ η‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg ζ, norm_nonneg η, mem_ball_zero_iff.mp hζ, hη1]
    exact (hasSum_one_sub_cpow_neg (a : ℂ) hmul).congr_fun fun n ↦ by
      dsimp only [c]; rw [mul_pow]; ring
  have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) := by
    refine continuousOn_of_forall_continuousAt fun ζ hζ ↦
      ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
    have hmul : ‖-(ζ * starRingEnd ℂ η)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg ζ, norm_nonneg η, mem_ball_zero_iff.mp hζ, hη1]
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one hmul
  obtain ⟨hgsq_int, hcomplex⟩ :=
    integral_powerSeries_mul_star_weightedDiskAreaMeasure ht hc_sum hg_cont hg_sum
  have htsum_summable : Summable (fun m : ℕ ↦ c m * star (c m) *
      ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
        Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ)) := by
    have hnorm_sum : Summable (fun m : ℕ ↦
        (1 + t)⁻¹ * ‖ordinaryHypergeometricCoefficient a a (2 + t) m * (‖η‖ ^ 2) ^ m‖) := by
      have hmem : ‖η‖ ^ 2 ∈
          Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a a (2 + t)).radius :=
        Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a a (2 + t))
          (by rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
              exact ENNReal.ofReal_lt_one.mpr (by nlinarith [norm_nonneg η]))
      exact (((ordinaryHypergeometricSeries ℝ a a (2 + t)).summable_norm_apply hmem).congr
        fun m ↦ by rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]).mul_left _
    refine Summable.of_norm_bounded hnorm_sum fun m ↦ ?_
    have hreal_c : c m * star (c m) * ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
          Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ) =
        (((c m * star (c m) * ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
            Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [hreal_c, Complex.norm_real, forelliRudin_coeff_re_eq a ht η m, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (by linarith)), Real.norm_eq_abs]
  have hre := congrArg Complex.re hcomplex
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hgsq_int,
    ← Complex.reCLM_apply, Complex.reCLM.map_tsum htsum_summable] at hre
  have hlhs : (∫ ζ, Complex.reCLM (g ζ * star (g ζ)) ∂weightedDiskAreaMeasure t) =
      ∫ ζ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * a)) ∂weightedDiskAreaMeasure t := by
    simp_rw [Complex.reCLM_apply]
    refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure t).mono fun ζ hζ ↦ ?_)
    have hconj_norm : ‖1 - ζ * starRingEnd ℂ η‖ = ‖1 - starRingEnd ℂ ζ * η‖ := by
      rw [← show starRingEnd ℂ (1 - starRingEnd ℂ ζ * η) = 1 - ζ * starRingEnd ℂ η by
        simp [mul_comm], Complex.norm_conj]
    have hcpow : ‖g ζ‖ = ‖1 - ζ * starRingEnd ℂ η‖ ^ (-a) := by
      dsimp only [g]
      rw [Complex.norm_cpow_of_ne_zero (one_sub_mul_conj_ne_zero hζ hη), Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, Real.exp_zero,
        div_one]
    dsimp only
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hcpow,
      hconj_norm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hhr := hasSum_ordinaryHypergeometric a a (2 + t)
    (z := ‖η‖ ^ 2) (by rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg η])
  have hrhs : (∑' m : ℕ, Complex.reCLM (c m * star (c m) *
      ((Real.Gamma ((m : ℝ) + 1) * Real.Gamma (t + 1) /
        Real.Gamma ((m : ℝ) + t + 2) : ℝ) : ℂ))) =
      (1 + t)⁻¹ * ordinaryHypergeometric a a (2 + t) (‖η‖ ^ 2) := by
    simp_rw [Complex.reCLM_apply]
    rw [tsum_congr (forelliRudin_coeff_re_eq a ht η), tsum_mul_left, hhr.tsum_eq]
  rw [← hlhs, hre, hrhs]

/-- **Liu's Forelli--Rudin exact hypergeometric identity (`diskAreaMeasure` form)**:
for all `a : ℝ`, `-1 < t`, and `η ∈ Metric.ball (0 : ℂ) 1`,
`∫ ζ, (1 - ‖ζ‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ ζ * η‖ ^ (2 * a) ∂diskAreaMeasure =`
`Real.Gamma (1 + t) / Real.Gamma (2 + t) * ordinaryHypergeometric a a (2 + t) (‖η‖ ^ 2)`. -/
theorem integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_rpow (a : ℝ) {t : ℝ} (ht : -1 < t)
    {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    ∫ ζ : ℂ, (1 - ‖ζ‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ ζ * η‖ ^ (2 * a) ∂diskAreaMeasure =
      Real.Gamma (1 + t) / Real.Gamma (2 + t) *
        ordinaryHypergeometric a a (2 + t) (‖η‖ ^ 2) := by
  have ht1 : 0 < 1 + t := by linarith
  have hGamma_eq : Real.Gamma (1 + t) / Real.Gamma (2 + t) = (1 + t)⁻¹ := by
    rw [show (2 + t : ℝ) = (1 + t) + 1 by ring, Real.Gamma_add_one ht1.ne']
    field_simp [ht1.ne', (Real.Gamma_pos_of_pos ht1).ne']
  rw [hGamma_eq, ← integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a ht hη,
    integral_weightedDiskAreaMeasure_eq]
  exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun ζ _ ↦ by
    dsimp only; rw [smul_eq_mul, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv])

end ForelliRudinHypergeometric

/-! ### 2. Radial Circle Supremum Norm `Complex.circleSupNorm` -/

section CircleSupNorm

/-- The radial supremum norm $M_\infty(f, r) = \sup_{|z| = r} \|f(z)\|$ of `f : ℂ → ℂ` on
`Metric.sphere (0 : ℂ) r`. -/
def circleSupNorm (f : ℂ → ℂ) (r : ℝ) : ℝ := sSup ((fun z : ℂ ↦ ‖f z‖) '' sphere (0 : ℂ) r)

/-- Definitional expansion of `Complex.circleSupNorm`. -/
theorem circleSupNorm_def (f : ℂ → ℂ) (r : ℝ) :
    circleSupNorm f r = sSup ((fun z : ℂ ↦ ‖f z‖) '' sphere (0 : ℂ) r) := rfl

/-- `Complex.circleSupNorm` is always nonnegative. -/
theorem circleSupNorm_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ circleSupNorm f r :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- For `r < 0`, `Metric.sphere (0 : ℂ) r` is empty so `Complex.circleSupNorm f r = 0`. -/
@[simp, grind =]
theorem circleSupNorm_of_neg (f : ℂ → ℂ) {r : ℝ} (hr : r < 0) : circleSupNorm f r = 0 := by
  have hem : sphere (0 : ℂ) r = ∅ := by
    ext z; simp only [mem_sphere_zero_iff_norm, mem_empty_iff_false, iff_false]
    linarith [norm_nonneg z]
  rw [circleSupNorm_def, hem, image_empty, Real.sSup_empty]

/-- At radius `r = 0`, `Complex.circleSupNorm f 0 = ‖f 0‖`. -/
@[simp, grind =]
theorem circleSupNorm_zero (f : ℂ → ℂ) : circleSupNorm f 0 = ‖f 0‖ := by
  rw [circleSupNorm_def, Metric.sphere_zero, image_singleton, csSup_singleton]

/-- The zero function has `Complex.circleSupNorm 0 r = 0` for all `r : ℝ`. -/
@[simp]
theorem circleSupNorm_fun_zero (r : ℝ) : circleSupNorm (0 : ℂ → ℂ) r = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · exact circleSupNorm_of_neg _ hr
  · have him : (fun z : ℂ ↦ ‖(0 : ℂ → ℂ) z‖) '' sphere (0 : ℂ) r = {0} := by
      ext x; simp only [Pi.zero_apply, norm_zero, mem_image, mem_sphere_zero_iff_norm,
        mem_singleton_iff]; constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (E := ℂ).mpr hr
        rw [mem_sphere_zero_iff_norm] at hz; exact ⟨z, hz, rfl⟩
    rw [circleSupNorm_def, him, csSup_singleton]

/-- Negation preserves `Complex.circleSupNorm`. -/
@[simp]
theorem circleSupNorm_neg (f : ℂ → ℂ) (r : ℝ) : circleSupNorm (-f) r = circleSupNorm f r := by
  rw [circleSupNorm_def, circleSupNorm_def]; simp only [Pi.neg_apply, norm_neg]

/-- For `0 ≤ r`, `Complex.circleSupNorm (fun _ ↦ c) r = ‖c‖`. -/
@[simp]
theorem circleSupNorm_const (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    circleSupNorm (fun _ : ℂ ↦ c) r = ‖c‖ := by
  rw [circleSupNorm_def, (NormedSpace.sphere_nonempty.mpr hr).image_const ‖c‖, csSup_singleton]

private lemma bddAbove_norm_image_sphere {f : ℂ → ℂ} {r : ℝ}
    (hf : ContinuousOn f (sphere (0 : ℂ) r)) :
    BddAbove ((fun z : ℂ ↦ ‖f z‖) '' sphere (0 : ℂ) r) :=
  ((isCompact_sphere (0 : ℂ) r).image_of_continuousOn hf.norm).bddAbove

/-- Pointwise bound `‖f z‖ ≤ circleSupNorm f r` for `z ∈ Metric.sphere (0 : ℂ) r`. -/
theorem norm_apply_le_circleSupNorm {f : ℂ → ℂ} {r : ℝ} (hf : ContinuousOn f (sphere (0 : ℂ) r))
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) : ‖f z‖ ≤ circleSupNorm f r :=
  le_csSup (bddAbove_norm_image_sphere hf) ⟨z, hz, rfl⟩

/-- Attainment of `Complex.circleSupNorm f r` on `Metric.sphere (0 : ℂ) r` for `0 ≤ r`. -/
theorem exists_mem_sphere_norm_eq_circleSupNorm {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere (0 : ℂ) r)) :
    ∃ z ∈ sphere (0 : ℂ) r, ‖f z‖ = circleSupNorm f r := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr) hf.norm
  exact ⟨z, hz, le_antisymm (norm_apply_le_circleSupNorm hf hz)
    (csSup_le ((NormedSpace.sphere_nonempty.mpr hr).image _) fun _ ⟨_, hw, h⟩ ↦ h ▸ hmax hw)⟩

/-- Upper bound criterion for `Complex.circleSupNorm`. -/
theorem circleSupNorm_le_of_forall_mem_sphere {f : ℂ → ℂ} {r M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) : circleSupNorm f r ≤ M := by
  rcases lt_or_ge r 0 with hr | hr
  · simpa [hr] using hM
  · exact csSup_le ((NormedSpace.sphere_nonempty.mpr hr).image _) fun _ ⟨z, hz, h1⟩ ↦ h1 ▸ h z hz

/-- Maximum-modulus monotonicity of `Complex.circleSupNorm` on `Metric.ball (0 : ℂ) 1`. -/
theorem circleSupNorm_mono_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) : circleSupNorm f r₁ ≤ circleSupNorm f r₂ := by
  rcases eq_or_lt_of_le (hr₁.trans hr₁₂) with hr₂0 | hr₂pos
  · rw [le_antisymm (hr₁₂.trans hr₂0.symm.le) hr₁, ← hr₂0]
  · have hsub_cb : closedBall (0 : ℂ) r₂ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₂
    have hd_cl : DiffContOnCl ℂ f (ball (0 : ℂ) r₂) :=
      ⟨hf.mono (ball_subset_ball hr₂.le),
        hf.continuousOn.mono (closure_ball_subset_closedBall.trans hsub_cb)⟩
    refine circleSupNorm_le_of_forall_mem_sphere (circleSupNorm_nonneg f r₂) fun z hz ↦ ?_
    have hz_cl : z ∈ closure (ball (0 : ℂ) r₂) := by
      rw [closure_ball (0 : ℂ) hr₂pos.ne', mem_closedBall_zero_iff]
      exact (mem_sphere_zero_iff_norm.mp hz).le.trans hr₁₂
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd_cl (fun w hw ↦ ?_) hz_cl
    rw [frontier_ball (0 : ℂ) hr₂pos.ne'] at hw
    exact norm_apply_le_circleSupNorm
      (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub_cb)) hw

/-- Continuity of `r ↦ circleSupNorm f r` on `Set.Ico (0 : ℝ) 1` when `f` is continuous on
`Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_circleSupNorm {f : ℂ → ℂ} (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    ContinuousOn (circleSupNorm f) (Ico (0 : ℝ) 1) := by
  have hIcc : ∀ R : ℝ, 0 < R → R < 1 → ContinuousOn (circleSupNorm f) (Icc (0 : ℝ) R) := by
    intro R hR0 hR1
    let K : Set (ℝ × ℂ) := Icc (0 : ℝ) R ×ˢ sphere (0 : ℂ) 1
    let F : ℝ × ℂ → ℝ := fun p ↦ ‖f ((p.1 : ℂ) * p.2)‖
    have hF_unif := (isCompact_Icc.prod (isCompact_sphere 0 1)).uniformContinuousOn_of_continuous
      ((hf.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
        continuous_snd).continuousOn (s := K) fun p hp ↦ by
        change (p.1 : ℂ) * p.2 ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hp.1.1,
          mem_sphere_zero_iff_norm.mp hp.2, mul_one]; exact hp.1.2.trans_lt hR1).norm)
    rw [Metric.continuousOn_iff]; intro r₁ hr₁ ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hF_unif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r₂ hr₂ hdist ↦ ?_⟩
    have hbound : ∀ a b : ℝ, a ∈ Icc 0 R → b ∈ Icc 0 R → dist a b < δ →
        circleSupNorm f a ≤ circleSupNorm f b + ε / 2 := fun a b ha hb hab ↦ by
      refine circleSupNorm_le_of_forall_mem_sphere
        (add_nonneg (circleSupNorm_nonneg f b) (half_pos hε).le) fun z hz ↦ ?_
      have hz_norm : ‖z‖ = a := mem_sphere_zero_iff_norm.mp hz
      obtain ⟨u, hu, hzu⟩ : ∃ u ∈ sphere (0 : ℂ) 1, (a : ℂ) * u = z := by
        rcases eq_or_lt_of_le ha.1 with ha0 | ha0
        · exact ⟨1, by simp, by simp [← ha0, norm_eq_zero.mp (hz_norm.trans ha0.symm)]⟩
        · refine ⟨z / (a : ℂ), ?_, mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr ha0.ne')⟩
          rw [mem_sphere_zero_iff_norm, norm_div, hz_norm, Complex.norm_of_nonneg ha0.le,
            div_self ha0.ne']
      have hdiff := hδ_unif (a, u) ⟨ha, hu⟩ (b, u) ⟨hb, hu⟩
        (by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hab)
      have hbu_le : F (b, u) ≤ circleSupNorm f b := by
        refine norm_apply_le_circleSupNorm
          (hf.mono (sphere_subset_closedBall.trans (closedBall_subset_ball (hb.2.trans_lt hR1)))) ?_
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_of_nonneg hb.1,
          mem_sphere_zero_iff_norm.mp hu, mul_one]
      have hFu_lt : F (a, u) - F (b, u) < ε / 2 := (abs_lt.mp (Real.dist_eq _ _ ▸ hdiff)).2
      rw [← hzu]; change F (a, u) ≤ _; linarith
    have h12 := hbound r₁ r₂ hr₁ hr₂ (by simpa [dist_comm] using hdist)
    have h21 := hbound r₂ r₁ hr₂ hr₁ hdist
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  intro r₀ hr₀; let R : ℝ := (r₀ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [hr₀.1]
  have hR1 : R < 1 := by dsimp [R]; linarith [hr₀.2]
  have hr₀R : r₀ < R := by dsimp [R]; linarith [hr₀.2]
  exact ((hIcc R hR0 hR1).continuousWithinAt ⟨hr₀.1, hr₀R.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hr₀R, fun _ hx ↦ ⟨hx.2.1, hx.1.le⟩⟩)

/-- `AEStronglyMeasurable` of `Complex.circleSupNorm f` on `Set.Ioo (0 : ℝ) 1`. -/
theorem aestronglyMeasurable_circleSupNorm_Ioo {f : ℂ → ℂ} (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable (circleSupNorm f) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ((continuousOn_circleSupNorm hf).mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo

/-- Borel measurability of `(Set.Ioo (0 : ℝ) 1).indicator (Complex.circleSupNorm f)`. -/
theorem measurable_indicator_circleSupNorm_Ioo {f : ℂ → ℂ} (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    Measurable ((Ioo (0 : ℝ) 1).indicator (circleSupNorm f)) := by
  classical
  rw [show (Ioo (0 : ℝ) 1).indicator (circleSupNorm f) =
      (Ioo (0 : ℝ) 1).piecewise (circleSupNorm f) 0 from by
    ext r; simp [Set.piecewise, Set.indicator]]
  exact ContinuousOn.measurable_piecewise
    ((continuousOn_circleSupNorm hf).mono Ioo_subset_Ico_self) continuousOn_const measurableSet_Ioo

end CircleSupNorm

/-! ### 3. Radial Supremum-Mean Weighted Bergman Inequality (GGPS) -/

section RadialSupremumInequality

/-- **Interior ball sub-mean-value inequality** for all `0 < p`: if `f` is holomorphic on
`Metric.ball (0 : ℂ) 1`, `0 < p`, `0 < ρ`, and `‖z₀‖ + ρ < 1`, then
`‖f z₀‖ ^ p ≤ (Real.pi * ρ ^ 2)⁻¹ * ∫ z in Metric.ball z₀ ρ, ‖f z‖ ^ p`. -/
theorem norm_rpow_le_inv_mul_setIntegral_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p : ℝ} (hp : 0 < p)
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : ‖z₀‖ + ρ < 1) :
    ‖f z₀‖ ^ p ≤ (Real.pi * ρ ^ 2)⁻¹ * ∫ z in ball z₀ ρ, ‖f z‖ ^ p := by
  let aff : ℂ → ℂ := fun w ↦ z₀ + (ρ : ℂ) * w
  let g : ℂ → ℂ := f ∘ aff
  have haff_maps_cb : MapsTo aff (closedBall (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    calc ‖z₀ + (ρ : ℂ) * w‖ ≤ ‖z₀‖ + ‖(ρ : ℂ) * w‖ := norm_add_le _ _
      _ = ‖z₀‖ + ρ * ‖w‖ := by rw [norm_mul, Complex.norm_of_nonneg hρ.le]
      _ ≤ ‖z₀‖ + ρ * 1 := by gcongr; exact mem_closedBall_zero_iff.mp hw
      _ < 1 := by linarith
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hf.comp ((differentiable_const _).add ((differentiable_const _).mul
      differentiable_id)).differentiableOn (haff_maps_cb.mono ball_subset_closedBall Subset.rfl)
  have hg_cont_cb : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    hf.continuousOn.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn haff_maps_cb
  have havg_le : ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖f z₀‖ ^ p ≤ Real.circleAverage (fun w ↦ ‖g w‖ ^ p) 0 s := fun s ⟨hs0, hs1⟩ ↦ by
    have hmono := DiskHardySpace.radialMean_mono hp hg_diff le_rfl hs0.le hs1
    have hr0 : DiskHardySpace.radialMean p g 0 = ‖f z₀‖ ^ p := by
      rw [DiskHardySpace.radialMean_eq_intervalIntegral]
      simp only [Complex.ofReal_zero, zero_mul, g, Function.comp_apply, aff, mul_zero, add_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    have hrs : DiskHardySpace.radialMean p g s = Real.circleAverage (fun w ↦ ‖g w‖ ^ p) 0 s := by
      rw [DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [circleMap_zero, mul_comm (θ : ℂ) Complex.I]
    rwa [hr0, hrs] at hmono
  have hg_int : Integrable (fun w ↦ ‖g w‖ ^ p) diskAreaMeasure :=
    integrable_diskAreaMeasure_iff.mpr
      (((hg_cont_cb.norm.rpow_const fun _ _ ↦ Or.inr hp.le).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
  have hint_mono : ‖f z₀‖ ^ p ≤ ∫ w, ‖g w‖ ^ p ∂diskAreaMeasure := by
    have hconst_int : Integrable (fun _ : ℂ ↦ ‖f z₀‖ ^ p) diskAreaMeasure := integrable_const _
    rw [← show ∫ _w, ‖f z₀‖ ^ p ∂diskAreaMeasure = ‖f z₀‖ ^ p by
        rw [integral_const, probReal_univ, one_smul],
      integral_diskAreaMeasure_eq_integral_circleAverage_real hconst_int,
      integral_diskAreaMeasure_eq_integral_circleAverage_real hg_int]
    refine setIntegral_mono_on (integrableOn_radial_circleAverage hconst_int)
      (integrableOn_radial_circleAverage hg_int) measurableSet_Ioo fun s hs ↦ ?_
    rw [Real.circleAverage_const]
    exact mul_le_mul_of_nonneg_left (havg_le s hs) (by linarith [hs.1])
  have haff_img : aff '' ball (0 : ℂ) 1 = ball z₀ ρ := by
    ext z; simp only [mem_image, mem_ball, dist_zero_right, aff]; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hρ.le]
      exact (mul_lt_mul_of_pos_left hw hρ).trans_eq (mul_one ρ)
    · intro hz; refine ⟨(z - z₀) / (ρ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_of_nonneg hρ.le, div_lt_one hρ]; simpa [dist_eq_norm] using hz
      · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ.ne'), add_sub_cancel]
  have hcov : ∫ z in ball z₀ ρ, ‖f z‖ ^ p = ρ ^ 2 * ∫ w in ball (0 : ℂ) 1, ‖g w‖ ^ p := by
    have hderiv : ∀ w, deriv aff w = (ρ : ℂ) := fun w ↦
      (((hasDerivAt_const w z₀).add ((hasDerivAt_const w (ρ : ℂ)).mul
        (hasDerivAt_id w))).congr_deriv (by ring)).deriv
    rw [← haff_img, TauCeti.integral_image_eq_integral_norm_deriv_sq_smul (f := aff)
      (fun _ _ ↦ (differentiableAt_const _).add ((differentiableAt_const _).mul
        differentiableAt_id))
      isOpen_ball.measurableSet (fun _ _ _ _ h ↦
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') (add_left_cancel h))
      (fun z ↦ ‖f z‖ ^ p),
      setIntegral_congr_fun isOpen_ball.measurableSet (g := fun w ↦ ρ ^ 2 • ‖g w‖ ^ p)
        fun w _ ↦ by rw [hderiv w, Complex.norm_of_nonneg hρ.le]; rfl,
      integral_smul, smul_eq_mul]
  refine hint_mono.trans_eq ?_
  rw [integral_diskAreaMeasure_eq, smul_eq_mul, hcov]; field_simp [Real.pi_pos.ne', hρ.ne']

private def dyadicLeft (k : ℕ) : ℝ := 1 - (2 : ℝ)⁻¹ ^ k

private def dyadicRight (k : ℕ) : ℝ := 1 - (2 : ℝ)⁻¹ ^ (k + 1)

private def dyadicRadius (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 2)

private lemma dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k := by
  dsimp [dyadicRadius]; positivity

private lemma dyadicLeft_nonneg (k : ℕ) : 0 ≤ dyadicLeft k := by
  dsimp [dyadicLeft]; linarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]

private lemma dyadicLeft_lt_dyadicRight (k : ℕ) : dyadicLeft k < dyadicRight k := by
  dsimp [dyadicLeft, dyadicRight]; rw [pow_succ]
  linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]

private lemma dyadicRight_lt_one (k : ℕ) : dyadicRight k < 1 := by
  dsimp [dyadicRight]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]

private lemma one_sub_dyadicRight_eq (k : ℕ) : 1 - dyadicRight k = 2 * dyadicRadius k := by
  dsimp [dyadicRight, dyadicRadius]; rw [pow_succ']; ring

private lemma setIntegral_weightedDiskAreaMeasure_eq_ball {α : ℝ} {s : Set ℂ}
    (hs : MeasurableSet s) (hs_sub : s ⊆ ball (0 : ℂ) 1) (h : ℂ → ℝ) :
    ∫ z in s, h z ∂weightedDiskAreaMeasure α =
      Real.pi⁻¹ * ∫ z in s, (1 - ‖z‖ ^ 2) ^ α * h z := by
  rw [← integral_indicator hs, integral_weightedDiskAreaMeasure_eq, integral_diskAreaMeasure_eq,
    smul_eq_mul]
  congr 1; rw [← integral_indicator isOpen_ball.measurableSet, ← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hzs : z ∈ s
  · simp [hzs, hs_sub hzs]
  · by_cases hzb : z ∈ ball (0 : ℂ) 1 <;> simp [hzs, hzb]

private lemma dyadic_ball_overlap_le_two (z : ℂ) (c : ℕ → ℂ)
    (hc : ∀ k : ℕ, ‖c k‖ = dyadicRight k) (N : ℕ) :
    ∑ k ∈ Finset.range N, (ball (c k) (dyadicRadius k)).indicator (fun _ ↦ (1 : ℝ)) z ≤ 2 := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun k ↦ z ∈ ball (c k) (dyadicRadius k))
  rw [show ∑ k ∈ Finset.range N, (ball (c k) (dyadicRadius k)).indicator (fun _ ↦ (1 : ℝ)) z =
      (S.card : ℝ) by simp only [Set.indicator_apply, Finset.sum_boole, S]]
  suffices hcard : S.card ≤ 2 by exact_mod_cast hcard
  have hbounds : ∀ k ∈ S,
      dyadicRadius k < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ 3 * dyadicRadius k := fun k hk ↦ by
    have hdist : ‖z - c k‖ < dyadicRadius k := mem_ball_iff_norm.mp (Finset.mem_filter.mp hk).2
    have h1 : ‖z‖ ≤ ‖c k‖ + ‖z - c k‖ := by simpa using norm_add_le (c k) (z - c k)
    have h2 : ‖c k‖ ≤ ‖z‖ + ‖z - c k‖ := by
      simpa [norm_sub_rev] using norm_add_le z (c k - z)
    rw [hc k] at h1 h2; have hrel := one_sub_dyadicRight_eq k; constructor <;> linarith
  have hgap : ∀ a ∈ S, ∀ b ∈ S, b < a + 2 := fun a ha b hb ↦ by
    by_contra hnot; have hab : a + 2 ≤ b := not_lt.mp hnot
    have ha_lo := (hbounds a ha).1; have hb_hi := (hbounds b hb).2
    have hrad : 3 * dyadicRadius b ≤ (3 / 4 : ℝ) * dyadicRadius a := by
      have hb_eq : dyadicRadius b =
          (2 : ℝ)⁻¹ ^ (b - (a + 2)) * ((1 / 4 : ℝ) * dyadicRadius a) := by
        dsimp [dyadicRadius]
        rw [show b + 2 = (b - (a + 2)) + ((a + 2) + 2) by omega, pow_add, pow_add, pow_add]
        norm_num; ring
      have hpow_le : (2 : ℝ)⁻¹ ^ (b - (a + 2)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [dyadicRadius_pos a]
    linarith [dyadicRadius_pos a]
  by_cases hne : S.Nonempty
  · let a : ℕ := S.min' hne
    have hsub : S ⊆ {a, a + 1} := fun b hb ↦ by
      have hle : a ≤ b := Finset.min'_le S b hb
      have hlt : b < a + 2 := hgap a (Finset.min'_mem S hne) b hb
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num

private lemma setLIntegral_Ioo_dyadicLeft_le (u : ℝ → ℝ≥0∞) (N : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) (dyadicLeft N), u r ≤
      ∑ k ∈ Finset.range N, ∫⁻ r in Ioo (dyadicLeft k) (dyadicRight k), u r := by
  induction N with
  | zero =>
    rw [show dyadicLeft 0 = 0 from by simp [dyadicLeft], Ioo_self, Measure.restrict_empty,
      lintegral_zero_measure]; simp
  | succ N ih =>
    have hstep : Ioo (0 : ℝ) (dyadicLeft (N + 1)) ⊆
        Ioo (0 : ℝ) (dyadicLeft N) ∪ Ico (dyadicLeft N) (dyadicRight N) := fun r hr ↦ by
      rcases lt_or_ge r (dyadicLeft N) with hlt | hge
      · exact Or.inl ⟨hr.1, hlt⟩
      · exact Or.inr ⟨hge, by simpa [dyadicLeft, dyadicRight] using hr.2⟩
    have hIco : ∫⁻ r in Ico (dyadicLeft N) (dyadicRight N), u r =
        ∫⁻ r in Ioo (dyadicLeft N) (dyadicRight N), u r :=
      MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ico.symm
    rw [Finset.sum_range_succ]
    exact ((lintegral_mono_set hstep).trans (lintegral_union_le u _ _)).trans
      (add_le_add ih (le_of_eq hIco))

private lemma dyadic_weight_lower_bound (α : ℝ) (k : ℕ) {z₀ z : ℂ}
    (hz_norm : ‖z₀‖ = dyadicRight k) (hz : z ∈ ball z₀ (dyadicRadius k)) :
    dyadicRadius k ^ α ≤ (min 1 ((6 : ℝ) ^ α))⁻¹ * (1 - ‖z‖ ^ 2) ^ α := by
  have hrad_pos := dyadicRadius_pos k
  have hdz : ‖z - z₀‖ < dyadicRadius k := mem_ball_iff_norm.mp hz
  have h1 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa using norm_add_le z₀ (z - z₀)
  have h2 : ‖z₀‖ ≤ ‖z‖ + ‖z - z₀‖ := by simpa [norm_sub_rev] using norm_add_le z (z₀ - z)
  rw [hz_norm] at h1 h2; have hrel := one_sub_dyadicRight_eq k
  have h1mz_lo : dyadicRadius k ≤ 1 - ‖z‖ := by linarith
  have h1mz_hi : 1 - ‖z‖ ≤ 3 * dyadicRadius k := by linarith
  have hz_lt1 : ‖z‖ < 1 := by linarith [one_sub_dyadicRight_eq k]
  have h1mzsq_lo : dyadicRadius k ≤ 1 - ‖z‖ ^ 2 := by
    rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]; nlinarith [norm_nonneg z]
  have h1mzsq_hi : 1 - ‖z‖ ^ 2 ≤ 6 * dyadicRadius k := by
    rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]; nlinarith [norm_nonneg z]
  have h1mzsq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rcases le_or_gt 0 α with hα0 | hα0
  · rw [min_eq_left (Real.one_le_rpow (by norm_num) hα0), inv_one, one_mul]
    exact Real.rpow_le_rpow hrad_pos.le h1mzsq_lo hα0
  · have hle := Real.rpow_le_rpow_of_nonpos h1mzsq_pos h1mzsq_hi hα0.le
    rw [Real.mul_rpow (by norm_num) hrad_pos.le] at hle
    rw [min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hα0.le)]
    have h6_pos : (0 : ℝ) < (6 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    calc dyadicRadius k ^ α = ((6 : ℝ) ^ α)⁻¹ * ((6 : ℝ) ^ α * dyadicRadius k ^ α) := by
          field_simp [h6_pos.ne']
      _ ≤ ((6 : ℝ) ^ α)⁻¹ * (1 - ‖z‖ ^ 2) ^ α := by gcongr

private lemma dyadic_interval_integral_le {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg_cont : ContinuousOn (fun r ↦ circleSupNorm f r ^ p * (1 - r) ^ (α + 1)) (Ico (0 : ℝ) 1))
    (k : ℕ) {z₀ : ℂ} (hz_norm : ‖z₀‖ = dyadicRight k)
    (hz_eq : ‖f z₀‖ = circleSupNorm f (dyadicRight k)) :
    ∫ r in Ioo (dyadicLeft k) (dyadicRight k), circleSupNorm f r ^ p * (1 - r) ^ (α + 1) ≤
      2 * (4 : ℝ) ^ (α + 1) * (min 1 ((6 : ℝ) ^ α))⁻¹ *
        ∫ z in ball z₀ (dyadicRadius k), ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have hα1 : 0 < α + 1 := by linarith
  have hrad_pos := dyadicRadius_pos k
  have hz_ball : ‖z₀‖ + dyadicRadius k < 1 := by rw [hz_norm]; linarith [one_sub_dyadicRight_eq k]
  have hBk_cb : closedBall z₀ (dyadicRadius k) ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - z₀‖ ≤ dyadicRadius k := mem_closedBall_iff_norm.mp hz
    have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa using norm_add_le z₀ (z - z₀)
    linarith
  let g : ℝ → ℝ := fun r ↦ circleSupNorm f r ^ p * (1 - r) ^ (α + 1)
  have hsub_int : IntegrableOn g (Ioo (dyadicLeft k) (dyadicRight k)) volume :=
    ((hg_cont.mono (Icc_subset_Ico_right (dyadicRight_lt_one k))).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self |>.mono_set
        (Ioo_subset_Ioo (dyadicLeft_nonneg k) le_rfl)
  have hpt_g : ∀ r ∈ Ioo (dyadicLeft k) (dyadicRight k),
      g r ≤ ‖f z₀‖ ^ p * (4 ^ (α + 1) * dyadicRadius k ^ (α + 1)) := fun r ⟨hr_lo, hr_hi⟩ ↦ by
    have hsup_le : circleSupNorm f r ^ p ≤ ‖f z₀‖ ^ p := by
      rw [hz_eq]
      exact Real.rpow_le_rpow (circleSupNorm_nonneg f r)
        (circleSupNorm_mono_of_differentiableOn hf ((dyadicLeft_nonneg k).trans hr_lo.le)
          hr_hi.le (dyadicRight_lt_one k)) hp.le
    have h1r_le : (1 - r) ^ (α + 1) ≤ (4 * dyadicRadius k) ^ (α + 1) := by
      refine Real.rpow_le_rpow (by linarith [hr_hi, dyadicRight_lt_one k]) ?_ hα1.le
      dsimp [dyadicLeft, dyadicRadius] at hr_lo ⊢; rw [pow_succ', pow_succ']; linarith
    rw [Real.mul_rpow (by norm_num) hrad_pos.le] at h1r_le
    exact mul_le_mul hsup_le h1r_le
      (Real.rpow_nonneg (by linarith [hr_hi, dyadicRight_lt_one k]) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hlen : (volume.real (Ioo (dyadicLeft k) (dyadicRight k))) = 2 * dyadicRadius k := by
    rw [Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicLeft_lt_dyadicRight k).le)]
    dsimp [dyadicLeft, dyadicRight, dyadicRadius]; rw [pow_succ', pow_succ']; ring
  have hint_g_le : ∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r ≤
      (2 * 4 ^ (α + 1) * dyadicRadius k ^ (α + 2)) * ‖f z₀‖ ^ p :=
    calc ∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r
        ≤ ∫ _r in Ioo (dyadicLeft k) (dyadicRight k),
            ‖f z₀‖ ^ p * (4 ^ (α + 1) * dyadicRadius k ^ (α + 1)) :=
          setIntegral_mono_on hsub_int (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo hpt_g
      _ = (2 * dyadicRadius k) * (‖f z₀‖ ^ p * (4 ^ (α + 1) * dyadicRadius k ^ (α + 1))) := by
          rw [setIntegral_const, smul_eq_mul, hlen]
      _ = (2 * 4 ^ (α + 1) * dyadicRadius k ^ (α + 2)) * ‖f z₀‖ ^ p := by
          have hrpow : dyadicRadius k * dyadicRadius k ^ (α + 1) = dyadicRadius k ^ (α + 2) := by
            conv_rhs => rw [show α + 2 = 1 + (α + 1) by ring, Real.rpow_add hrad_pos, Real.rpow_one]
          linear_combination 2 * 4 ^ (α + 1) * ‖f z₀‖ ^ p * hrpow
  have hstep1 : (2 * 4 ^ (α + 1) * dyadicRadius k ^ (α + 2)) * ‖f z₀‖ ^ p ≤
      (2 * 4 ^ (α + 1) * dyadicRadius k ^ α) *
        (Real.pi⁻¹ * ∫ z in ball z₀ (dyadicRadius k), ‖f z‖ ^ p) := by
    have hle := mul_le_mul_of_nonneg_left
      (norm_rpow_le_inv_mul_setIntegral_ball hf hp hrad_pos hz_ball)
      (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (α + 1)))
        (Real.rpow_nonneg hrad_pos.le (α + 2)))
    have hpow2 : dyadicRadius k ^ (α + 2) = dyadicRadius k ^ α * dyadicRadius k ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (dyadicRadius k) 2, ← Real.rpow_add hrad_pos]; norm_num
    refine hle.trans_eq ?_
    rw [mul_inv, hpow2]; field_simp [Real.pi_pos.ne', hrad_pos.ne']
  have hfp_int_Bk : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball z₀ (dyadicRadius k)) volume :=
    (((hf.continuousOn.mono hBk_cb).norm.rpow_const fun _ _ ↦
      Or.inr hp.le).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
  have hf_w_int_Bk : IntegrableOn (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖f z‖ ^ p)
      (ball z₀ (dyadicRadius k)) volume :=
    ((((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).rpow_const fun z hz ↦ by
      refine Or.inl ?_; dsimp only [Pi.sub_apply, Pi.pow_apply]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hBk_cb hz)
      nlinarith [norm_nonneg z]).mul
      ((hf.continuousOn.mono hBk_cb).norm.rpow_const fun _ _ ↦ Or.inr hp.le)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hint_ball : dyadicRadius k ^ α * ∫ z in ball z₀ (dyadicRadius k), ‖f z‖ ^ p ≤
      (min 1 ((6 : ℝ) ^ α))⁻¹ *
        ∫ z in ball z₀ (dyadicRadius k), (1 - ‖z‖ ^ 2) ^ α * ‖f z‖ ^ p := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on (hfp_int_Bk.const_mul _) (hf_w_int_Bk.const_mul _)
      isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dyadic_weight_lower_bound α k hz_norm hz)
      (Real.rpow_nonneg (norm_nonneg _) _)
  calc ∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r
      ≤ (2 * 4 ^ (α + 1) * dyadicRadius k ^ (α + 2)) * ‖f z₀‖ ^ p := hint_g_le
    _ ≤ (2 * 4 ^ (α + 1) * dyadicRadius k ^ α) *
          (Real.pi⁻¹ * ∫ z in ball z₀ (dyadicRadius k), ‖f z‖ ^ p) := hstep1
    _ = (2 * 4 ^ (α + 1)) * Real.pi⁻¹ *
          (dyadicRadius k ^ α * ∫ z in ball z₀ (dyadicRadius k), ‖f z‖ ^ p) := by ring
    _ ≤ (2 * 4 ^ (α + 1)) * Real.pi⁻¹ * ((min 1 ((6 : ℝ) ^ α))⁻¹ *
          ∫ z in ball z₀ (dyadicRadius k), (1 - ‖z‖ ^ 2) ^ α * ‖f z‖ ^ p) := by gcongr
    _ = 2 * (4 : ℝ) ^ (α + 1) * (min 1 ((6 : ℝ) ^ α))⁻¹ *
          ∫ z in ball z₀ (dyadicRadius k), ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
        rw [setIntegral_weightedDiskAreaMeasure_eq_ball isOpen_ball.measurableSet
          (ball_subset_closedBall.trans hBk_cb)]; ring

private lemma sum_ball_setIntegral_le_two_mul {p α : ℝ} {f : ℂ → ℂ}
    (hf_int : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure α))
    (z_seq : ℕ → ℂ) (hz_norm : ∀ k : ℕ, ‖z_seq k‖ = dyadicRight k) (N : ℕ) :
    ∑ k ∈ Finset.range N,
      ∫ z in ball (z_seq k) (dyadicRadius k), ‖f z‖ ^ p ∂weightedDiskAreaMeasure α ≤
        2 * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  let μ := weightedDiskAreaMeasure α
  let ind : ℕ → ℂ → ℝ :=
    fun k z ↦ (ball (z_seq k) (dyadicRadius k)).indicator (fun _ ↦ (1 : ℝ)) z * ‖f z‖ ^ p
  have h_ind_eq : ∀ k : ℕ,
      ∫ z in ball (z_seq k) (dyadicRadius k), ‖f z‖ ^ p ∂μ = ∫ z, ind k z ∂μ := fun k ↦ by
    rw [← integral_indicator isOpen_ball.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ ball (z_seq k) (dyadicRadius k) <;> simp [ind, hz])
  have h_ind_int : ∀ k : ℕ, Integrable (ind k) μ := fun k ↦ by
    have heq : ind k = (ball (z_seq k) (dyadicRadius k)).indicator (fun z ↦ ‖f z‖ ^ p) := by
      ext z; by_cases hz : z ∈ ball (z_seq k) (dyadicRadius k) <;> simp [ind, hz]
    rw [heq]; exact hf_int.indicator isOpen_ball.measurableSet
  have hsum_int : ∀ M : ℕ, Integrable (fun z ↦ ∑ k ∈ Finset.range M, ind k z) μ := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => simp_rw [Finset.sum_range_succ]; exact ih.add (h_ind_int M)
  have hsum_eq : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ∫ z, ind k z ∂μ = ∫ z, (∑ k ∈ Finset.range M, ind k z) ∂μ :=
    fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih, ← integral_add (hsum_int M) (h_ind_int M)]
                     simp_rw [Finset.sum_range_succ]
  rw [Finset.sum_congr rfl fun k _ ↦ h_ind_eq k, hsum_eq N]
  refine (integral_mono (hsum_int N) (hf_int.const_mul 2) fun z ↦ ?_).trans_eq
    (integral_const_mul _ _)
  dsimp only [ind]; rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (dyadic_ball_overlap_le_two z z_seq hz_norm N)
    (Real.rpow_nonneg (norm_nonneg _) _)

private lemma tendsto_setLIntegral_dyadicLeft {f : ℂ → ℂ} {p α : ℝ}
    (hf_cont : ContinuousOn f (ball (0 : ℂ) 1)) :
    let g : ℝ → ℝ := fun r ↦ circleSupNorm f r ^ p * (1 - r) ^ (α + 1)
    Tendsto (fun N : ℕ ↦ ∫⁻ r in Ioo (0 : ℝ) (dyadicLeft N), ENNReal.ofReal (g r))
      atTop (𝓝 (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r))) := by
  intro g
  have hmono_ind : ∀ᵐ r ∂volume, Monotone (fun N : ℕ ↦
      (Ioo (0 : ℝ) (dyadicLeft N)).indicator (fun r ↦ ENNReal.ofReal (g r)) r) :=
    Eventually.of_forall fun r m n hmn ↦
      indicator_le_indicator_of_subset (Ioo_subset_Ioo_right (by
        dsimp [dyadicLeft]
        linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hmn]))
        (fun _ ↦ bot_le) r
  have hdyad_lim : Tendsto dyadicLeft atTop (𝓝 (1 : ℝ)) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    rw [show dyadicLeft = fun N : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ N from rfl]
    simpa using tendsto_const_nhds.sub h0
  have hdyad_lt : ∀ n : ℕ, dyadicLeft n < 1 := fun n ↦ by
    dsimp [dyadicLeft]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]
  have htend_ind : ∀ r : ℝ, Tendsto (fun N : ℕ ↦
      (Ioo (0 : ℝ) (dyadicLeft N)).indicator (fun r ↦ ENNReal.ofReal (g r)) r)
      atTop (𝓝 ((Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (g r)) r)) := fun r ↦ by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hdyad_lim).1 r hr.2)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      rw [indicator_of_mem hr, indicator_of_mem (mem_Ioo.mpr ⟨hr.1, hN n hn⟩)]
    · have hnot : ∀ n : ℕ, r ∉ Ioo (0 : ℝ) (dyadicLeft n) :=
        fun n hn ↦ hr ⟨hn.1, hn.2.trans (hdyad_lt n)⟩
      simp [indicator_of_notMem hr, indicator_of_notMem (hnot _)]
  have hmeas_g : Measurable ((Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (g r))) := by
    have hmul : (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (g r)) =
        fun r ↦ (Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal
          (((Ioo (0 : ℝ) 1).indicator (circleSupNorm f) r) ^ p * (1 - r) ^ (α + 1))) r := by
      ext r; by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr, g]
    rw [hmul]
    exact ((((measurable_indicator_circleSupNorm_Ioo hf_cont).pow_const p).mul
      ((measurable_const.sub measurable_id).pow_const (α + 1))).ennreal_ofReal).indicator
      measurableSet_Ioo
  simp_rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun N ↦ ?_) hmono_ind
    (Eventually.of_forall htend_ind)
  have hsub : (Ioo (0 : ℝ) (dyadicLeft N)).indicator (fun r ↦ ENNReal.ofReal (g r)) =
      (Ioo (0 : ℝ) (dyadicLeft N)).indicator
        ((Ioo (0 : ℝ) 1).indicator (fun r ↦ ENNReal.ofReal (g r))) := by
    ext r; by_cases hr : r ∈ Ioo (0 : ℝ) (dyadicLeft N)
    · rw [indicator_of_mem hr, indicator_of_mem hr,
        indicator_of_mem (mem_Ioo.mpr ⟨hr.1, hr.2.trans (hdyad_lt N)⟩)]
    · simp [hr]
  rw [hsub]; exact (hmeas_g.indicator measurableSet_Ioo).aemeasurable

/-- **Radial supremum-mean weighted Bergman inequality (Galanopoulos--Girela--Peláez--Siskakis)**:
for all `0 < p` and `-1 < α`, there exists `C > 0` such that for every `f : ℂ → ℂ` holomorphic
on `Metric.ball (0 : ℂ) 1` with `‖f ·‖ ^ p` integrable against `Complex.weightedDiskAreaMeasure α`,
`r ↦ circleSupNorm f r ^ p * (1 - r) ^ (α + 1)` is integrable on `(0, 1)` and its integral is
bounded by `C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α`. -/
theorem exists_integral_circleSupNorm_rpow_mul_one_sub_rpow_le {p α : ℝ} (hp : 0 < p)
    (hα : -1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      Integrable (fun z ↦ ‖f z‖ ^ p) (weightedDiskAreaMeasure α) →
      IntegrableOn (fun r : ℝ ↦ circleSupNorm f r ^ p * (1 - r) ^ (α + 1))
        (Ioo (0 : ℝ) 1) volume ∧
      ∫ r in Ioo (0 : ℝ) 1, circleSupNorm f r ^ p * (1 - r) ^ (α + 1) ≤
        C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
  have hα1 : 0 < α + 1 := by linarith
  let C₀ : ℝ := 2 * (4 : ℝ) ^ (α + 1) * (min 1 ((6 : ℝ) ^ α))⁻¹
  let C : ℝ := 2 * C₀
  have hC0_pos : 0 < C₀ := by
    have : 0 < min 1 ((6 : ℝ) ^ α) := lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) α)
    dsimp [C₀]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun f hf hf_int ↦ ?_⟩
  let g : ℝ → ℝ := fun r ↦ circleSupNorm f r ^ p * (1 - r) ^ (α + 1)
  have hg_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ g r := fun r ⟨_, hr1⟩ ↦
    mul_nonneg (Real.rpow_nonneg (circleSupNorm_nonneg f r) p)
      (Real.rpow_nonneg (sub_pos.mpr hr1).le (α + 1))
  have hg_cont : ContinuousOn g (Ico (0 : ℝ) 1) :=
    ((continuousOn_circleSupNorm hf.continuousOn).rpow_const fun _ _ ↦ Or.inr hp.le).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα1.le)
  choose z_seq hz_mem hz_eq using fun k : ℕ ↦
    exists_mem_sphere_norm_eq_circleSupNorm
      ((dyadicLeft_nonneg k).trans (dyadicLeft_lt_dyadicRight k).le)
      (hf.continuousOn.mono (sphere_subset_closedBall.trans
        (closedBall_subset_ball (dyadicRight_lt_one k))))
  have hz_norm : ∀ k : ℕ, ‖z_seq k‖ = dyadicRight k :=
    fun k ↦ mem_sphere_zero_iff_norm.mp (hz_mem k)
  have hN_lint : ∀ N : ℕ, ∫⁻ r in Ioo (0 : ℝ) (dyadicLeft N), ENNReal.ofReal (g r) ≤
      ENNReal.ofReal (C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α) := fun N ↦ by
    have hk_lint : ∀ k : ℕ, ∫⁻ r in Ioo (dyadicLeft k) (dyadicRight k), ENNReal.ofReal (g r) =
        ENNReal.ofReal (∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r) := fun k ↦
      (ofReal_integral_eq_lintegral_ofReal
        (((hg_cont.mono (Icc_subset_Ico_right (dyadicRight_lt_one k))).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self |>.mono_set
            (Ioo_subset_Ioo (dyadicLeft_nonneg k) le_rfl))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          hg_nn r ⟨(dyadicLeft_nonneg k).trans_lt hr.1, hr.2.trans (dyadicRight_lt_one k)⟩)).symm
    have hsum_int_le : (∑ k ∈ Finset.range N, ∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r) ≤
        C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α :=
      calc ∑ k ∈ Finset.range N, ∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r
          ≤ ∑ k ∈ Finset.range N, C₀ *
              ∫ z in ball (z_seq k) (dyadicRadius k), ‖f z‖ ^ p ∂weightedDiskAreaMeasure α :=
            Finset.sum_le_sum fun k _ ↦
              dyadic_interval_integral_le hp hα hf hg_cont k (hz_norm k) (hz_eq k)
        _ = C₀ * ∑ k ∈ Finset.range N,
              ∫ z in ball (z_seq k) (dyadicRadius k), ‖f z‖ ^ p ∂weightedDiskAreaMeasure α :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C₀ * (2 * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α) :=
            mul_le_mul_of_nonneg_left
              (sum_ball_setIntegral_le_two_mul hf_int z_seq hz_norm N) hC0_pos.le
        _ = C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by dsimp [C]; ring
    calc ∫⁻ r in Ioo (0 : ℝ) (dyadicLeft N), ENNReal.ofReal (g r)
        ≤ ∑ k ∈ Finset.range N, ∫⁻ r in Ioo (dyadicLeft k) (dyadicRight k), ENNReal.ofReal (g r) :=
          setLIntegral_Ioo_dyadicLeft_le (fun r ↦ ENNReal.ofReal (g r)) N
      _ = ∑ k ∈ Finset.range N,
            ENNReal.ofReal (∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r) := by simp_rw [hk_lint]
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N, ∫ r in Ioo (dyadicLeft k) (dyadicRight k), g r) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ setIntegral_nonneg measurableSet_Ioo fun r hr ↦
            hg_nn r ⟨(dyadicLeft_nonneg k).trans_lt hr.1, hr.2.trans (dyadicRight_lt_one k)⟩).symm
      _ ≤ ENNReal.ofReal (C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α) :=
          ENNReal.ofReal_le_ofReal hsum_int_le
  have hfull_lint : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r) ≤
      ENNReal.ofReal (C * ∫ z, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α) :=
    le_of_tendsto (tendsto_setLIntegral_dyadicLeft hf.continuousOn) (Eventually.of_forall hN_lint)
  have hg_fin : IntegrableOn g (Ioo (0 : ℝ) 1) volume := by
    refine ⟨(hg_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [HasFiniteIntegral, show ∫⁻ r in Ioo (0 : ℝ) 1, ‖g r‖ₑ =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (g r) from
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ Real.eNorm_of_nonneg (hg_nn r hr)]
    exact hfull_lint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_fin, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hg_fin
    (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))).mp (hofReal.symm ▸ hfull_lint)

/-- **Weighted Bergman space specialization of the radial supremum-mean inequality**:
for `1 ≤ p` and `-1 < α`, there exists `C > 0` such that for every
`f : DiskWeightedBergmanSpace p α`,
`∫ r in Ioo 0 1, circleSupNorm f r ^ p * (1 - r) ^ (α + 1) ≤ C * ‖f‖ ^ p`. -/
theorem DiskWeightedBergmanSpace.exists_integral_circleSupNorm_rpow_mul_one_sub_rpow_le
    (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : DiskWeightedBergmanSpace p α,
      IntegrableOn (fun r : ℝ ↦ circleSupNorm f r ^ p * (1 - r) ^ (α + 1))
        (Ioo (0 : ℝ) 1) volume ∧
      ∫ r in Ioo (0 : ℝ) 1, circleSupNorm f r ^ p * (1 - r) ^ (α + 1) ≤ C * ‖f‖ ^ p := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  obtain ⟨C, hC, hbd⟩ :=
    Complex.exists_integral_circleSupNorm_rpow_mul_one_sub_rpow_le hp (Fact.out : -1 < α)
  refine ⟨C, hC, fun f ↦ ?_⟩
  have hf := hbd f f.differentiableOn f.integrable_norm_rpow
  rwa [← f.norm_rpow_eq_integral] at hf

end RadialSupremumInequality

/-! ### 4. Concrete Evaluation Witnesses -/

section Witnesses

private lemma ordinaryHypergeometric_zero_zero (c x : ℝ) :
    ordinaryHypergeometric 0 0 c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only; rw [tsum_eq_single 0]
  · simp
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [ascPochhammer_succ_left]

/-- At `η = 0`, Liu's Forelli--Rudin integral against `Complex.diskAreaMeasure` evaluates to
`Real.Gamma (1 + t) / Real.Gamma (2 + t)`. -/
theorem integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_zero (a : ℝ) {t : ℝ}
    (ht : -1 < t) :
    ∫ ζ : ℂ, (1 - ‖ζ‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ ζ * 0‖ ^ (2 * a) ∂diskAreaMeasure =
      Real.Gamma (1 + t) / Real.Gamma (2 + t) := by
  rw [integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_rpow a ht (mem_ball_self zero_lt_one)]
  simp

/-- At `η = 0`, Liu's Forelli--Rudin integral against `Complex.weightedDiskAreaMeasure t`
evaluates to `(1 + t)⁻¹`. -/
theorem integral_weightedDiskAreaMeasure_norm_sub_conj_mul_zero (a : ℝ) {t : ℝ}
    (ht : -1 < t) :
    ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * 0‖ ^ (-(2 * a)) ∂weightedDiskAreaMeasure t =
      (1 + t)⁻¹ := by
  rw [integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow a ht (mem_ball_self zero_lt_one)]
  simp

/-- At `a = 0`, Liu's Forelli--Rudin integral against `Complex.diskAreaMeasure` evaluates to
`Real.Gamma (1 + t) / Real.Gamma (2 + t)`. -/
theorem integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_zero_param {t : ℝ} (ht : -1 < t)
    {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    ∫ ζ : ℂ, (1 - ‖ζ‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ ζ * η‖ ^ (2 * (0 : ℝ))
        ∂diskAreaMeasure =
      Real.Gamma (1 + t) / Real.Gamma (2 + t) := by
  rw [integral_one_sub_norm_sq_rpow_div_norm_sub_conj_mul_rpow 0 ht hη,
    ordinaryHypergeometric_zero_zero, mul_one]

/-- At `a = 0`, Liu's Forelli--Rudin integral against `Complex.weightedDiskAreaMeasure t`
evaluates to `(1 + t)⁻¹`. -/
theorem integral_weightedDiskAreaMeasure_norm_sub_conj_mul_zero_param {t : ℝ} (ht : -1 < t)
    {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * η‖ ^ (-(2 * (0 : ℝ))) ∂weightedDiskAreaMeasure t =
      (1 + t)⁻¹ := by
  rw [integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow 0 ht hη,
    ordinaryHypergeometric_zero_zero, mul_one]

/-- Nontrivial off-origin polynomial witness for Liu's Forelli--Rudin identity: at `a = -1`,
`t = 0`, and `η = 1 / 2`, the integral evaluates to `9 / 8`. -/
theorem integral_weightedDiskAreaMeasure_norm_sub_conj_mul_neg_two_half :
    ∫ ζ : ℂ, ‖1 - starRingEnd ℂ ζ * (1 / 2 : ℂ)‖ ^ (-(2 * (-1 : ℝ)))
        ∂weightedDiskAreaMeasure 0 =
      9 / 8 := by
  have hη : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  rw [integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow (-1) (by norm_num : (-1 : ℝ) < 0) hη,
    ordinaryHypergeometric_eq_tsum]; dsimp only
  have htsum : (∑' n : ℕ, ordinaryHypergeometricCoefficient (-1 : ℝ) (-1) (2 + 0) n •
      (‖(1 / 2 : ℂ)‖ ^ 2) ^ n) = 9 / 8 := by
    rw [tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, smul_eq_mul, add_zero, pow_one, one_div, norm_inv, Complex.norm_ofNat]
      norm_num [ordinaryHypergeometricCoefficient]
    · intro n hn
      have hn2 : 2 ≤ n := by rw [Finset.mem_range, not_lt] at hn; exact hn
      have h0 : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 := by
        rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num]
        exact ascPochhammer_eval_neg_natCast_of_lt (by omega)
      simp [ordinaryHypergeometricCoefficient, h0]
  rw [htsum]; norm_num

/-- `Complex.circleSupNorm` on the monomial `z ↦ z ^ n` equals `r ^ n` for every `0 ≤ r`. -/
theorem circleSupNorm_pow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    circleSupNorm (fun z : ℂ ↦ z ^ n) r = r ^ n := by
  rw [circleSupNorm_def]
  have heq : (fun z : ℂ ↦ ‖z ^ n‖) '' sphere (0 : ℂ) r = {r ^ n} := by
    ext x; simp only [mem_image, mem_sphere_zero_iff_norm, norm_pow, mem_singleton_iff]; constructor
    · rintro ⟨z, hz, rfl⟩; rw [hz]
    · rintro rfl; obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (E := ℂ).mpr hr
      rw [mem_sphere_zero_iff_norm] at hz; exact ⟨z, hz, by rw [hz]⟩
  rw [heq, csSup_singleton]

/-- `Complex.circleSupNorm` on `DiskWeightedBergmanSpace.monomial p α n` equals `r ^ n` for
every `0 ≤ r < 1`. -/
theorem circleSupNorm_monomial (p α : ℝ) [Fact (-1 < α)] (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    circleSupNorm (DiskWeightedBergmanSpace.monomial p α n) r = r ^ n := by
  have hcongr : circleSupNorm (DiskWeightedBergmanSpace.monomial p α n) r =
      circleSupNorm (fun z : ℂ ↦ z ^ n) r := by
    rw [circleSupNorm_def, circleSupNorm_def]; congr 1; ext x
    simp only [mem_image, mem_sphere_zero_iff_norm]; constructor <;> rintro ⟨z, hz, rfl⟩
    · exact ⟨z, hz, by
        rw [DiskWeightedBergmanSpace.monomial_apply_of_mem p α n
          (by rw [mem_ball_zero_iff, hz]; exact hr1)]⟩
    · exact ⟨z, hz, by
        rw [DiskWeightedBergmanSpace.monomial_apply_of_mem p α n
          (by rw [mem_ball_zero_iff, hz]; exact hr1)]⟩
  rw [hcongr, circleSupNorm_pow n hr0]

/-- Explicit evaluation of the weighted radial supremum integral on the constant monomial
`DiskWeightedBergmanSpace.monomial p α 0` (`1`) for `-1 < α`. -/
theorem integral_circleSupNorm_monomial_zero_rpow (p α : ℝ) [Fact (-1 < α)] :
    ∫ r in Ioo (0 : ℝ) 1,
        circleSupNorm (DiskWeightedBergmanSpace.monomial p α 0) r ^ p * (1 - r) ^ (α + 1) =
      (α + 2)⁻¹ := by
  have hα : -1 < α := Fact.out
  have hα2 : 0 < α + 2 := by linarith
  have hcongr : ∫ r in Ioo (0 : ℝ) 1,
        circleSupNorm (DiskWeightedBergmanSpace.monomial p α 0) r ^ p * (1 - r) ^ (α + 1) =
      ∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ (α + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [circleSupNorm_monomial p α 0 hr.1.le hr.2, pow_zero, Real.one_rpow, one_mul]
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ t ^ (α + 1)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl (by linarith)), show α + 1 + 1 = α + 2 by ring,
    Real.zero_rpow hα2.ne', sub_zero, Real.one_rpow, one_div]

end Witnesses

end Complex

end
