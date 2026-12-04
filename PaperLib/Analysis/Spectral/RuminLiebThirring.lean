/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LiebThirring.SpinDensityMatrix
public import PaperLib.Analysis.LiebThirring.ThomasFermiHydrogen

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Rumin's 3D Lieb–Thirring Kinetic Inequality and Quantitative Bathtub Stability

This module proves two fundamental spectral–variational inequalities on $\mathbb{R}^3$:

1. **Rumin's three-dimensional Lieb–Thirring kinetic energy inequality** (Rumin 2011):
   for any single-spin fermionic density matrix $0 \le \gamma \le 1$ on
   $L^2(\mathbb{R}^3;\mathbb{C})$ with finite trace and finite kinetic energy,
   $$c_{\mathrm{R}} \int_{\mathbb{R}^3} \rho_\gamma(x)^{5/3}\,dx \le
       \mathrm{Tr}(-\Delta \gamma),
     \qquad c_{\mathrm{R}} = \frac{9}{35}(6\pi^2)^{2/3},$$
   together with its $q$-spin corollary for admissible density matrices on
   $L^2(\mathbb{R}^3 \times \mathrm{Fin}\,q; \mathbb{C})$.
2. **Quantitative three-dimensional bathtub stability**:
   for any measurable momentum distribution $f : \mathbb{R}^3 \to [0, 1]$ with $f$ and
   $\|p\|^2 f(p)$ integrable, density $r = (2\pi)^{-3}\int f$, and non-idempotency defect
   $d = (2\pi)^{-3}\int f(1 - f)$,
   $$c_{\mathrm{stab}}\, d^2 \le r^{1/3}\left(\frac{1}{(2\pi)^3}\int_{\mathbb{R}^3}
     \frac{1}{2}\|p\|^2 f(p)\,dp - c_1 r^{5/3}\right),$$
   with $c_1 = \frac{3}{10}(6\pi^2)^{2/3} = 2^{2/3} c_{\mathrm{TF}}$ and
   $c_{\mathrm{stab}} = \frac{3\pi^2}{56 (6\pi^2)^{1/3}}$.

## Main declarations

* `PaperLib.Spectral.ruminConst3D`, `PaperLib.Spectral.ruminConst3D_pos`
* `PaperLib.Spectral.liebThirring_kinetic_singleSpin`
* `PaperLib.Spectral.liebThirring_kinetic_spin`
* `PaperLib.Spectral.bathtubKineticConst`, `PaperLib.Spectral.bathtubStabConst`
* `PaperLib.Spectral.bathtub_kinetic_stability`

## References

* M. Rumin, *Balanced distribution-energy inequalities and related entropy bounds*,
  Duke Math. J. **160** (2011), no. 3, 567–597. DOI: `10.1215/00127094-1444305`.
* R. L. Frank, A. Laptev, T. Weidl, *Schrödinger Operators: Eigenvalues and Lieb–Thirring
  Inequalities*, Cambridge Univ. Press, 2022. ISBN: `978-1-009-21843-6`.
* E. H. Lieb, M. Loss, *Analysis*, 2nd ed., AMS, 2001. ISBN: `978-0-8218-2783-3`.
* H. Siedentop, *Das asymptotische Verhalten der Grundzustandsenergie des Müllerfunktionals
  für schwere Atome*, J. Phys. A **42** (2009), 085201. DOI: `10.1088/1751-8113/42/8/085201`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Real

namespace PaperLib.Spectral

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Rumin's 3D Lieb–Thirring Kinetic Energy Inequality -/

section RuminLiebThirring

/-- Rumin's explicit constant in the 3D single-spin Lieb–Thirring kinetic energy inequality:
$c_{\mathrm{R}} = \frac{9}{35}(6\pi^2)^{2/3}$. -/
def ruminConst3D : ℝ := (9 / 35 : ℝ) * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `ruminConst3D`. -/
theorem ruminConst3D_def :
    ruminConst3D = (9 / 35 : ℝ) * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
  rw [ruminConst3D]

/-- Positivity of `ruminConst3D`. -/
@[simp]
theorem ruminConst3D_pos : 0 < ruminConst3D := by
  rw [ruminConst3D_def]
  have := Real.pi_pos
  positivity

private lemma volume_ball_R3_real {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure R3).real (ball (0 : R3) R) = (4 / 3 : ℝ) * Real.pi * R ^ 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR 3),
    ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  ring

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h1 := Lp.norm_def f
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f), eLpNorm'] at h1
  simp only [ENNReal.toReal_ofNat, one_div] at h1
  have hfin : (∫⁻ x : α, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ∞ := by
    have hlt := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f), eLpNorm'] at hlt
    simp only [ENNReal.toReal_ofNat, one_div] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  have hpow : (∫⁻ x : α, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [hpow] at h1 hfin
  rw [h1, ENNReal.ofReal_pow (ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin).ne,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma integral_norm_sq_eq_norm_sq_lp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) :
    ∫ x : α, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have hint : Integrable (fun x : α ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h1 : ENNReal.ofReal (∫ x : α, ‖f x‖ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ← lintegral_enorm_sq_eq_ofReal_norm_sq]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp h1

private lemma integral_rumin_threshold {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    ∫⁻ e in Ioi (0 : ℝ), ENNReal.ofReal ((max 0 (Real.sqrt r - c * e ^ (3 / 4 : ℝ))) ^ 2) =
      ENNReal.ofReal ((9 / 35 : ℝ) * c ^ (-(4 / 3 : ℝ)) * r ^ (5 / 3 : ℝ)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [Real.sqrt_zero, zero_sub, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0),
      mul_zero, ENNReal.ofReal_zero]
    have hcont : Continuous (fun e : ℝ ↦
        ENNReal.ofReal ((max (0 : ℝ) (-(c * e ^ (3 / 4 : ℝ)))) ^ 2)) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_const.max
          ((continuous_const.mul
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4))).neg)).pow 2)
    refine (lintegral_eq_zero_iff' hcont.aemeasurable).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with e he
    have hle : -(c * e ^ (3 / 4 : ℝ)) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg hc.le (Real.rpow_nonneg (le_of_lt he) _))
    simp only [Pi.zero_apply, max_eq_left hle, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
  · let E : ℝ := (Real.sqrt r / c) ^ (4 / 3 : ℝ)
    have hE_pos : 0 < E := by positivity
    have hE_pow : c * E ^ (3 / 4 : ℝ) = Real.sqrt r := by
      dsimp [E]
      rw [← Real.rpow_mul (by positivity),
        show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      field_simp [hc.ne']
    have hcongr :
        (∫⁻ e in Ioi (0 : ℝ),
          ENNReal.ofReal ((max 0 (Real.sqrt r - c * e ^ (3 / 4 : ℝ))) ^ 2)) =
        ∫⁻ e in Ioo (0 : ℝ) E, ENNReal.ofReal ((Real.sqrt r - c * e ^ (3 / 4 : ℝ)) ^ 2) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext e
      by_cases he0 : 0 < e
      · by_cases heE : e < E
        · have hle : c * e ^ (3 / 4 : ℝ) ≤ Real.sqrt r := by
            rw [← hE_pow]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow he0.le heE.le (by norm_num)) hc.le
          simp only [Set.mem_Ioi, Set.mem_Ioo, he0, heE, and_self, indicator_of_mem,
            max_eq_right (sub_nonneg.mpr hle)]
        · push Not at heE
          have hge : Real.sqrt r ≤ c * e ^ (3 / 4 : ℝ) := by
            rw [← hE_pow]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hE_pos.le heE (by norm_num)) hc.le
          simp only [Set.mem_Ioi, Set.mem_Ioo, he0, not_lt.mpr heE, and_false, indicator_of_mem,
            indicator_of_notMem, not_false_eq_true, max_eq_left (sub_nonpos.mpr hge),
            zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
      · simp [he0]
    rw [hcongr]
    have hint : IntegrableOn (fun e : ℝ ↦ (Real.sqrt r - c * e ^ (3 / 4 : ℝ)) ^ 2)
        (Ioo (0 : ℝ) E) volume :=
      ((continuous_const.sub (continuous_const.mul
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)))).pow 2).continuousOn
          |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hE_pos.le]
    congr 1
    let P : ℝ → ℝ := fun e ↦
      r * e - (8 / 7 : ℝ) * Real.sqrt r * c * e ^ (7 / 4 : ℝ) +
        (2 / 5 : ℝ) * c ^ 2 * e ^ (5 / 2 : ℝ)
    have hcont : Continuous (fun e : ℝ ↦ (Real.sqrt r - c * e ^ (3 / 4 : ℝ)) ^ 2) :=
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)))).pow 2
    have hP_cont : Continuous P := by
      dsimp [P]
      exact ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).add
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    have hderiv : ∀ e ∈ Ioo (0 : ℝ) E,
        HasDerivAt P ((Real.sqrt r - c * e ^ (3 / 4 : ℝ)) ^ 2) e := by
      intro e he
      have he_pos : 0 < e := he.1
      have h1 : HasDerivAt (fun t : ℝ ↦ r * t) r e := by
        simpa using (hasDerivAt_id e).const_mul r
      have h2 : HasDerivAt (fun t : ℝ ↦ (8 / 7 : ℝ) * Real.sqrt r * c * t ^ (7 / 4 : ℝ))
          (2 * Real.sqrt r * c * e ^ (3 / 4 : ℝ)) e := by
        have hp := (Real.hasDerivAt_rpow_const (p := (7 / 4 : ℝ)) (Or.inl he_pos.ne')).const_mul
          ((8 / 7 : ℝ) * Real.sqrt r * c)
        exact hp.congr_deriv (by rw [show (7 / 4 : ℝ) - 1 = 3 / 4 by norm_num]; ring)
      have h3 : HasDerivAt (fun t : ℝ ↦ (2 / 5 : ℝ) * c ^ 2 * t ^ (5 / 2 : ℝ))
          (c ^ 2 * (e ^ (3 / 4 : ℝ)) ^ 2) e := by
        have hp := (Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl he_pos.ne')).const_mul
          ((2 / 5 : ℝ) * c ^ 2)
        exact hp.congr_deriv (by
          rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, ← Real.rpow_natCast (e ^ (3 / 4 : ℝ)) 2,
            ← Real.rpow_mul he_pos.le, show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 2 by norm_num]
          ring)
      refine ((h1.sub h2).add h3).congr_deriv ?_
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
      nlinarith [hsq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hE_pos.le hP_cont.continuousOn
      hderiv (hcont.intervalIntegrable 0 E)]
    have hP0 : P 0 = 0 := by
      simp [P, Real.zero_rpow (by norm_num : (7 / 4 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
    rw [hP0, sub_zero]
    have hE74 : E ^ (7 / 4 : ℝ) = E * (Real.sqrt r / c) := by
      have : (7 / 4 : ℝ) = 1 + 3 / 4 := by norm_num
      rw [this, Real.rpow_add hE_pos, Real.rpow_one]
      have hq : E ^ (3 / 4 : ℝ) = Real.sqrt r / c := by
        dsimp [E]; rw [← Real.rpow_mul (by positivity),
          show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [hq]
    have hE52 : E ^ (5 / 2 : ℝ) = E * (r / c ^ 2) := by
      have : (5 / 2 : ℝ) = 1 + 3 / 2 := by norm_num
      rw [this, Real.rpow_add hE_pos, Real.rpow_one]
      have hq : E ^ (3 / 2 : ℝ) = r / c ^ 2 := by
        dsimp [E]
        rw [← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * (3 / 2 : ℝ) = 2 by norm_num,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
          Real.sq_sqrt hr_pos.le]
      rw [hq]
    have hEr : r * E = c ^ (-(4 / 3 : ℝ)) * r ^ (5 / 3 : ℝ) := by
      dsimp [E]
      rw [Real.div_rpow (Real.sqrt_nonneg r) hc.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hr_pos.le, show (1 / 2 : ℝ) * (4 / 3 : ℝ) = 2 / 3 by norm_num,
        div_eq_mul_inv, ← Real.rpow_neg hc.le]
      calc r * (r ^ (2 / 3 : ℝ) * c ^ (-(4 / 3 : ℝ)))
          = c ^ (-(4 / 3 : ℝ)) * (r ^ (1 : ℝ) * r ^ (2 / 3 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = c ^ (-(4 / 3 : ℝ)) * r ^ (5 / 3 : ℝ) := by
            rw [← Real.rpow_add hr_pos]; norm_num
    dsimp [P]
    rw [hE74, hE52]
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
    calc r * E - 8 / 7 * Real.sqrt r * c * (E * (Real.sqrt r / c)) +
            2 / 5 * c ^ 2 * (E * (r / c ^ 2))
        = (9 / 35 : ℝ) * (r * E) := by
          field_simp [hc.ne']
          nlinarith [hsq]
      _ = (9 / 35 : ℝ) * c ^ (-(4 / 3 : ℝ)) * r ^ (5 / 3 : ℝ) := by rw [hEr]; ring

private lemma sq_sub_pos_le_tsum_of_add {lam : ℕ → ℝ} {a b : ℕ → ℂ} {M : ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (hM : 0 ≤ M)
    (ha_sum : ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖a n‖ₑ ^ 2 ≤ ENNReal.ofReal M) :
    ENNReal.ofReal ((max 0 (Real.sqrt (∑' n : ℕ, lam n * ‖a n + b n‖ ^ 2) - Real.sqrt M)) ^ 2) ≤
      ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖b n‖ₑ ^ 2 := by
  set B : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖b n‖ₑ ^ 2
  by_cases hBtop : B = ∞
  · rw [hBtop]; exact le_top
  · have hb_sum : Summable (fun n : ℕ ↦ lam n * ‖b n‖ ^ 2) := by
      refine ENNReal.summable_toReal hBtop |>.congr fun n ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (hlam n),
        ENNReal.toReal_ofReal (mul_nonneg (hlam n) (sq_nonneg _))]
    have ha_ne_top : (∑' n : ℕ, ENNReal.ofReal (lam n) * ‖a n‖ₑ ^ 2) ≠ ∞ :=
      (ha_sum.trans_lt ENNReal.ofReal_lt_top).ne
    have ha_real_sum : Summable (fun n : ℕ ↦ lam n * ‖a n‖ ^ 2) := by
      refine ENNReal.summable_toReal ha_ne_top |>.congr fun n ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (hlam n),
        ENNReal.toReal_ofReal (mul_nonneg (hlam n) (sq_nonneg _))]
    have ha_le_M : ∑' n : ℕ, lam n * ‖a n‖ ^ 2 ≤ M := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha_sum
      rw [ENNReal.toReal_ofReal hM] at h1
      have heq : (∑' n : ℕ, ENNReal.ofReal (lam n) * ‖a n‖ₑ ^ 2).toReal =
          ∑' n : ℕ, lam n * ‖a n‖ ^ 2 := by
        have h2 : (fun n : ℕ ↦ ENNReal.ofReal (lam n) * ‖a n‖ₑ ^ 2) =
            fun n ↦ ENNReal.ofReal (lam n * ‖a n‖ ^ 2) := by
          ext n; rw [ENNReal.ofReal_mul (hlam n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [h2, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hlam n) (sq_nonneg _))
            ha_real_sum,
          ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ mul_nonneg (hlam n) (sq_nonneg _))]
      linarith
    have hB_eq : B = ENNReal.ofReal (∑' n : ℕ, lam n * ‖b n‖ ^ 2) := by
      have h2 : (fun n : ℕ ↦ ENNReal.ofReal (lam n) * ‖b n‖ₑ ^ 2) =
          fun n ↦ ENNReal.ofReal (lam n * ‖b n‖ ^ 2) := by
        ext n; rw [ENNReal.ofReal_mul (hlam n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      dsimp [B]
      rw [h2, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hlam n) (sq_nonneg _)) hb_sum]
    have hab_sum : Summable (fun n : ℕ ↦ lam n * ‖a n + b n‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hlam n) (sq_nonneg _)) (fun n ↦ ?_)
        ((ha_real_sum.mul_left 2).add (hb_sum.mul_left 2))
      have htr : ‖a n + b n‖ ^ 2 ≤ 2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2 := by
        have h1 := norm_add_le (a n) (b n)
        nlinarith [sq_nonneg (‖a n‖ - ‖b n‖), norm_nonneg (a n), norm_nonneg (b n),
          norm_nonneg (a n + b n)]
      have h2 := mul_le_mul_of_nonneg_left htr (hlam n)
      linarith
    have hcross_sum : Summable (fun n : ℕ ↦ lam n * (‖a n‖ * ‖b n‖)) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (hlam n) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (fun n ↦ ?_) (ha_real_sum.add hb_sum)
      have h1 : ‖a n‖ * ‖b n‖ ≤ ‖a n‖ ^ 2 + ‖b n‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a n‖ - ‖b n‖)]
      have h2 := mul_le_mul_of_nonneg_left h1 (hlam n)
      linarith
    have hcs : (∑' n : ℕ, lam n * (‖a n‖ * ‖b n‖)) ≤
        Real.sqrt (∑' n : ℕ, lam n * ‖a n‖ ^ 2) * Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2) := by
      have hfin (s : Finset ℕ) : (∑ n ∈ s, lam n * (‖a n‖ * ‖b n‖)) ≤
          Real.sqrt (∑ n ∈ s, lam n * ‖a n‖ ^ 2) * Real.sqrt (∑ n ∈ s, lam n * ‖b n‖ ^ 2) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq s
          (fun n ↦ Real.sqrt (lam n) * ‖a n‖) (fun n ↦ Real.sqrt (lam n) * ‖b n‖)
        have hlhs : ∑ n ∈ s, (Real.sqrt (lam n) * ‖a n‖) * (Real.sqrt (lam n) * ‖b n‖) =
            ∑ n ∈ s, lam n * (‖a n‖ * ‖b n‖) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hsq' : Real.sqrt (lam n) * Real.sqrt (lam n) = lam n := Real.mul_self_sqrt (hlam n)
          calc (Real.sqrt (lam n) * ‖a n‖) * (Real.sqrt (lam n) * ‖b n‖)
              = (Real.sqrt (lam n) * Real.sqrt (lam n)) * (‖a n‖ * ‖b n‖) := by ring
            _ = lam n * (‖a n‖ * ‖b n‖) := by rw [hsq']
        have hrhs1 : ∑ n ∈ s, (Real.sqrt (lam n) * ‖a n‖) ^ 2 =
            ∑ n ∈ s, lam n * ‖a n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hlam n)]
        have hrhs2 : ∑ n ∈ s, (Real.sqrt (lam n) * ‖b n‖) ^ 2 =
            ∑ n ∈ s, lam n * ‖b n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hlam n)]
        rw [hlhs, hrhs1, hrhs2] at hsq
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hlam n) (sq_nonneg _))]
        exact Real.le_sqrt_of_sq_le hsq
      refine le_of_tendsto_of_tendsto hcross_sum.hasSum
        ((Real.continuous_sqrt.tendsto _ |>.comp ha_real_sum.hasSum).mul
          (Real.continuous_sqrt.tendsto _ |>.comp hb_sum.hasSum))
        (Eventually.of_forall hfin)
    have htri : ∑' n : ℕ, lam n * ‖a n + b n‖ ^ 2 ≤
        (Real.sqrt (∑' n : ℕ, lam n * ‖a n‖ ^ 2) +
          Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2)) ^ 2 := by
      have hstep : ∑' n : ℕ, lam n * ‖a n + b n‖ ^ 2 ≤
          ∑' n : ℕ, (lam n * ‖a n‖ ^ 2 + 2 * (lam n * (‖a n‖ * ‖b n‖)) + lam n * ‖b n‖ ^ 2) := by
        refine hab_sum.tsum_le_tsum (fun n ↦ ?_)
          ((ha_real_sum.add (hcross_sum.mul_left 2)).add hb_sum)
        have h1 := norm_add_le (a n) (b n)
        have h2 : ‖a n + b n‖ ^ 2 ≤ ‖a n‖ ^ 2 + 2 * (‖a n‖ * ‖b n‖) + ‖b n‖ ^ 2 := by
          nlinarith [norm_nonneg (a n), norm_nonneg (b n), norm_nonneg (a n + b n)]
        have h3 := mul_le_mul_of_nonneg_left h2 (hlam n)
        linarith
      rw [Summable.tsum_add (ha_real_sum.add (hcross_sum.mul_left 2)) hb_sum,
        Summable.tsum_add ha_real_sum (hcross_sum.mul_left 2), tsum_mul_left] at hstep
      have hsqA : Real.sqrt (∑' n : ℕ, lam n * ‖a n‖ ^ 2) ^ 2 = ∑' n : ℕ, lam n * ‖a n‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun n ↦ mul_nonneg (hlam n) (sq_nonneg _))
      have hsqB : Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2) ^ 2 = ∑' n : ℕ, lam n * ‖b n‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun n ↦ mul_nonneg (hlam n) (sq_nonneg _))
      nlinarith [hstep, hcs, hsqA, hsqB]
    have hsqrt_tri : Real.sqrt (∑' n : ℕ, lam n * ‖a n + b n‖ ^ 2) ≤
        Real.sqrt M + Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2) := by
      calc Real.sqrt (∑' n : ℕ, lam n * ‖a n + b n‖ ^ 2)
          ≤ Real.sqrt (∑' n : ℕ, lam n * ‖a n‖ ^ 2) + Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2) :=
            (Real.sqrt_le_sqrt htri).trans_eq (Real.sqrt_sq (by positivity))
        _ ≤ Real.sqrt M + Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2) := by
            linarith [Real.sqrt_le_sqrt ha_le_M]
    rw [hB_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax_le : max 0 (Real.sqrt (∑' n : ℕ, lam n * ‖a n + b n‖ ^ 2) - Real.sqrt M) ≤
        Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2) :=
      max_le (Real.sqrt_nonneg _) (by linarith)
    calc (max 0 (Real.sqrt (∑' n : ℕ, lam n * ‖a n + b n‖ ^ 2) - Real.sqrt M)) ^ 2
        ≤ (Real.sqrt (∑' n : ℕ, lam n * ‖b n‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
      _ = ∑' n : ℕ, lam n * ‖b n‖ ^ 2 :=
          Real.sq_sqrt (tsum_nonneg fun n ↦ mul_nonneg (hlam n) (sq_nonneg _))

private lemma rumin_cutoff_density_bound
    {γ : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {φ : ℕ → Lp ℂ 2 (volume : Measure R3)} {lam : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n) (hφ_norm : ∀ n, lam n ≠ 0 → ‖φ n‖ = 1)
    (hφ_orth : ∀ i j, i ≠ j → ⟪φ i, φ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    {e : ℝ} (he : 0 < e) :
    (∫⁻ x : R3,
      ENNReal.ofReal ((max 0 (Real.sqrt (LiebThirring.oneBodyDensity γ x) -
        Real.sqrt ((6 * Real.pi ^ 2)⁻¹) * e ^ (3 / 4 : ℝ))) ^ 2)) ≤
      ∑' n : ℕ, ENNReal.ofReal (lam n) *
        ∫⁻ p in (ball (0 : R3) (Real.sqrt e))ᶜ,
          ‖(Lp.bochnerPlancherelEquiv R3 ℂ (φ n)) p‖ₑ ^ 2 := by
  let F := Lp.bochnerPlancherelEquiv R3 ℂ
  let B : Set R3 := ball (0 : R3) (Real.sqrt e)
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hB_fin : volume B < ∞ := measure_ball_lt_top
  let lowLp (n : ℕ) : Lp ℂ 2 (volume : Measure R3) :=
    F.symm (MemLp.toLp (B.indicator (F (φ n)))
      ((Lp.memLp (F (φ n))).indicator hB_meas.nullMeasurableSet))
  let highLp (n : ℕ) : Lp ℂ 2 (volume : Measure R3) :=
    F.symm (MemLp.toLp (Bᶜ.indicator (F (φ n)))
      ((Lp.memLp (F (φ n))).indicator hB_meas.compl.nullMeasurableSet))
  have hsplit (n : ℕ) : φ n = lowLp n + highLp n := by
    apply F.injective
    rw [map_add]
    dsimp only [lowLp, highLp]
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    ext1
    filter_upwards
      [MemLp.coeFn_toLp ((Lp.memLp (F (φ n))).indicator hB_meas.nullMeasurableSet),
       MemLp.coeFn_toLp ((Lp.memLp (F (φ n))).indicator hB_meas.compl.nullMeasurableSet),
       Lp.coeFn_add
         (MemLp.toLp (B.indicator (F (φ n)))
           ((Lp.memLp (F (φ n))).indicator hB_meas.nullMeasurableSet))
         (MemLp.toLp (Bᶜ.indicator (F (φ n)))
           ((Lp.memLp (F (φ n))).indicator hB_meas.compl.nullMeasurableSet))]
      with p h1 h2 hadd
    rw [hadd, Pi.add_apply, h1, h2]
    by_cases hp : p ∈ B <;> simp [hp]
  let c2pi : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc2pi_nn : 0 ≤ c2pi := by dsimp [c2pi]; have := Real.pi_pos; positivity
  let vHatFun (x : R3) : R3 → ℂ :=
    B.indicator fun p ↦ (c2pi : ℂ) * Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)
  have hvHat_memLp (x : R3) : MemLp (vHatFun x) 2 (volume : Measure R3) := by
    have hmeas : AEStronglyMeasurable (vHatFun x) volume := by
      have hcont : Continuous (fun p : R3 ↦
          (c2pi : ℂ) * Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)) := by
        have h1 : Continuous (fun p : R3 ↦ (⟪x, p⟫_ℝ : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
        exact continuous_const.mul (Complex.continuous_exp.comp (h1.neg.mul continuous_const))
      exact hcont.aestronglyMeasurable.indicator hB_meas
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hfn : (fun p : R3 ↦ ‖vHatFun x p‖ ^ 2) = B.indicator (fun _ ↦ c2pi ^ 2) := by
      ext p
      by_cases hp : p ∈ B
      · simp only [vHatFun, indicator_of_mem hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hc2pi_nn,
          show -(⟪x, p⟫_ℝ : ℂ) * Complex.I = ((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I by simp,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · simp [vHatFun, hp]
    rw [hfn, integrable_indicator_iff hB_meas]
    exact integrableOn_const hB_fin.ne
  let v (x : R3) : Lp ℂ 2 (volume : Measure R3) := F.symm ((hvHat_memLp x).toLp (vHatFun x))
  have hv_norm_sq (x : R3) : ‖v x‖ ^ 2 = (6 * Real.pi ^ 2)⁻¹ * e ^ (3 / 2 : ℝ) := by
    have h1 : ‖v x‖ ^ 2 = ∫ p : R3, ‖vHatFun x p‖ ^ 2 := by
      dsimp [v]
      rw [LinearIsometryEquiv.norm_map, ← integral_norm_sq_eq_norm_sq_lp]
      refine integral_congr_ae ((hvHat_memLp x).coeFn_toLp.mono fun p hp ↦ ?_)
      dsimp only
      rw [hp]
    rw [h1]
    have hfn : (fun p : R3 ↦ ‖vHatFun x p‖ ^ 2) = B.indicator (fun _ ↦ c2pi ^ 2) := by
      ext p
      by_cases hp : p ∈ B
      · simp only [vHatFun, indicator_of_mem hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hc2pi_nn,
          show -(⟪x, p⟫_ℝ : ℂ) * Complex.I = ((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I by simp,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · simp [vHatFun, hp]
    rw [hfn, integral_indicator hB_meas, setIntegral_const, smul_eq_mul,
      volume_ball_R3_real (Real.sqrt_nonneg e)]
    have hc2 : c2pi ^ 2 = (2 * Real.pi) ^ (-3 : ℝ) := by
      dsimp [c2pi]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by have := Real.pi_pos; positivity)]
      norm_num
    have hsq3 : Real.sqrt e ^ 3 = e ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul he.le]
      norm_num
    rw [hc2, hsq3, Real.rpow_neg (by have := Real.pi_pos; positivity),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [Real.pi_ne_zero]
    ring
  have hlow_ae (n : ℕ) : (lowLp n : R3 → ℂ) =ᵐ[volume] fun x ↦ ⟪v x, φ n⟫_ℂ := by
    have hmem : MemLp (B.indicator (F (φ n))) 2 volume :=
      (Lp.memLp (F (φ n))).indicator hB_meas.nullMeasurableSet
    have hint : Integrable (B.indicator (F (φ n))) volume := by
      rw [integrable_indicator_iff hB_meas]
      have hsq : Integrable (fun p : R3 ↦ ‖(F (φ n)) p‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (F (φ n)))).mp
          (Lp.memLp (F (φ n)))
      have hdom : IntegrableOn (fun p : R3 ↦ (1 : ℝ) + ‖(F (φ n)) p‖ ^ 2) B volume :=
        (integrableOn_const hB_fin.ne).add hsq.integrableOn
      refine hdom.mono' (Lp.aestronglyMeasurable (F (φ n))).restrict (.of_forall fun p ↦ ?_)
      nlinarith [sq_nonneg (‖(F (φ n)) p‖ - 1)]
    filter_upwards [hint.coeFn_bochnerPlancherelEquiv_symm_toLp hmem] with x hx
    change (F.symm (hmem.toLp (B.indicator (F (φ n))))) x = ⟪v x, φ n⟫_ℂ
    rw [hx, MeasureTheory.bochnerFourierInv_apply, finrank_euclideanSpace_fin]
    have hinner : ⟪v x, φ n⟫_ℂ = ⟪(hvHat_memLp x).toLp (vHatFun x), F (φ n)⟫_ℂ := by
      dsimp [v]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (F.inner_map_map (F.symm ((hvHat_memLp x).toLp (vHatFun x))) (φ n)).symm
    rw [hinner, L2.inner_def]
    have hae_int : (fun p : R3 ↦ ⟪((hvHat_memLp x).toLp (vHatFun x)) p, (F (φ n)) p⟫_ℂ) =ᵐ[volume]
        fun p : R3 ↦ (c2pi : ℂ) * (Complex.exp ((⟪p, x⟫_ℝ : ℂ) * Complex.I) *
          B.indicator (F (φ n)) p) := by
      filter_upwards [(hvHat_memLp x).coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply']
      by_cases hpB : p ∈ B
      · simp only [vHatFun, indicator_of_mem hpB, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          map_neg, Complex.conj_I, neg_mul_neg, real_inner_comm x p]
        ring
      · simp [vHatFun, hpB]
    rw [integral_congr_ae hae_int, integral_const_mul]
    simp only [c2pi, Complex.real_smul, smul_eq_mul, Nat.cast_ofNat]
  have hbound_x (x : R3) :
      (∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪v x, φ n⟫_ℂ‖ₑ ^ 2) ≤
        ENNReal.ofReal ((6 * Real.pi ^ 2)⁻¹ * e ^ (3 / 2 : ℝ)) := by
    have hsum : HasSum (fun n ↦ lam n * ‖⟪v x, φ n⟫_ℂ‖ ^ 2) (⟪v x, γ (v x)⟫_ℂ).re := by
      refine (hquad (v x)).congr_fun fun n ↦ ?_
      rw [norm_inner_symm]
    have hre_le : (⟪v x, γ (v x)⟫_ℂ).re ≤ (6 * Real.pi ^ 2)⁻¹ * e ^ (3 / 2 : ℝ) := by
      have h1 : 0 ≤ (⟪(1 - γ) (v x), v x⟫_ℂ).re :=
        ((ContinuousLinearMap.isPositive_iff_complex (1 - γ)).mp
          (ContinuousLinearMap.le_def.mp hγ_le) (v x)).2
      have h2 : (⟪(1 - γ) (v x), v x⟫_ℂ).re = ‖v x‖ ^ 2 - (⟪v x, γ (v x)⟫_ℂ).re := by
        rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re]
        have hself : (⟪v x, v x⟫_ℂ).re = ‖v x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (v x)
        have hsym : (⟪γ (v x), v x⟫_ℂ).re = (⟪v x, γ (v x)⟫_ℂ).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        linarith
      linarith [hv_norm_sq x]
    have htsum_eq : (∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪v x, φ n⟫_ℂ‖ₑ ^ 2) =
        ENNReal.ofReal (⟪v x, γ (v x)⟫_ℂ).re := by
      have hfn : (fun n : ℕ ↦ ENNReal.ofReal (lam n) * ‖⟪v x, φ n⟫_ℂ‖ₑ ^ 2) =
          fun n ↦ ENNReal.ofReal (lam n * ‖⟪v x, φ n⟫_ℂ‖ ^ 2) := by
        ext n; rw [ENNReal.ofReal_mul (hlam_nn n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hfn, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (hlam_nn n) (sq_nonneg _)) hsum.summable, hsum.tsum_eq]
    rw [htsum_eq]
    exact ENNReal.ofReal_le_ofReal hre_le
  have hae_pointwise :
      ∀ᵐ x : R3,
        ENNReal.ofReal ((max 0 (Real.sqrt (LiebThirring.oneBodyDensity γ x) -
          Real.sqrt ((6 * Real.pi ^ 2)⁻¹) * e ^ (3 / 4 : ℝ))) ^ 2) ≤
        ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖(highLp n) x‖ₑ ^ 2 := by
    have hae_all : ∀ᵐ x : R3, ∀ n : ℕ, (φ n) x = ⟪v x, φ n⟫_ℂ + (highLp n) x := by
      rw [ae_all_iff]
      intro n
      have heq_lp : (φ n : R3 → ℂ) =ᵐ[volume] fun x ↦ (lowLp n) x + (highLp n) x := by
        have h1 : (φ n : R3 → ℂ) =ᵐ[volume] ((lowLp n + highLp n : Lp ℂ 2 volume) : R3 → ℂ) := by
          rw [hsplit n]
        exact h1.trans (Lp.coeFn_add (lowLp n) (highLp n))
      filter_upwards [heq_lp, hlow_ae n] with x hx1 hx2
      rw [hx1, hx2]
    have hdens := LiebThirring.oneBodyDensity_ae_eq_tsum_of_spectral
      hγ_pos hγ_tr hlam_nn hφ_norm hφ_orth hquad
    have hsqrtM : Real.sqrt ((6 * Real.pi ^ 2)⁻¹ * e ^ (3 / 2 : ℝ)) =
        Real.sqrt ((6 * Real.pi ^ 2)⁻¹) * e ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (e ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul he.le, show (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 / 4 by norm_num]
    filter_upwards [hdens, hae_all] with x hdx hax
    rw [hdx, ← hsqrtM]
    have htsum_congr : (∑' n : ℕ, lam n * ‖(φ n) x‖ ^ 2) =
        ∑' n : ℕ, lam n * ‖⟪v x, φ n⟫_ℂ + (highLp n) x‖ ^ 2 :=
      tsum_congr fun n ↦ by rw [hax n]
    rw [htsum_congr]
    exact sq_sub_pos_le_tsum_of_add hlam_nn (by positivity) (hbound_x x)
  calc (∫⁻ x : R3,
        ENNReal.ofReal ((max 0 (Real.sqrt (LiebThirring.oneBodyDensity γ x) -
          Real.sqrt ((6 * Real.pi ^ 2)⁻¹) * e ^ (3 / 4 : ℝ))) ^ 2))
      ≤ ∫⁻ x : R3, ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖(highLp n) x‖ₑ ^ 2 :=
        lintegral_mono_ae hae_pointwise
    _ = ∑' n : ℕ, ∫⁻ x : R3, ENNReal.ofReal (lam n) * ‖(highLp n) x‖ₑ ^ 2 :=
        lintegral_tsum fun n ↦ ((Lp.aestronglyMeasurable (highLp n)).eNorm.pow_const 2).const_mul _
    _ = ∑' n : ℕ, ENNReal.ofReal (lam n) *
          ∫⁻ p in Bᶜ, ‖(F (φ n)) p‖ₑ ^ 2 := by
        refine tsum_congr fun n ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hplan : (∫⁻ x : R3, ‖(highLp n) x‖ₑ ^ 2) =
            ∫⁻ p : R3, ‖(F (highLp n)) p‖ₑ ^ 2 := by
          rw [lintegral_enorm_sq_eq_ofReal_norm_sq, lintegral_enorm_sq_eq_ofReal_norm_sq,
            F.norm_map (highLp n)]
        rw [hplan]
        have hFhigh : (F (highLp n) : R3 → ℂ) =ᵐ[volume] Bᶜ.indicator (F (φ n)) := by
          dsimp only [highLp]
          rw [LinearIsometryEquiv.apply_symm_apply]
          exact MemLp.coeFn_toLp ((Lp.memLp (F (φ n))).indicator hB_meas.compl.nullMeasurableSet)
        rw [lintegral_congr_ae (hFhigh.mono fun p hp ↦ by rw [hp]),
          ← lintegral_indicator hB_meas.compl]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ Bᶜ <;> simp [hp]

/-- **Rumin's 3D Lieb–Thirring kinetic energy inequality (single spin)**: for any positive
trace-class operator $0 \le \gamma \le 1$ on $L^2(\mathbb{R}^3; \mathbb{C})$ with finite kinetic
energy, $\rho_\gamma^{5/3} \in L^1(\mathbb{R}^3)$ and
$c_{\mathrm{R}} \int \rho_\gamma(x)^{5/3}\,dx \le \mathrm{Tr}(-\Delta \gamma)$. -/
theorem liebThirring_kinetic_singleSpin
    {γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞)
    (hγ_kin : LiebThirring.kineticEnergyENorm γ ≠ ∞) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ)) volume ∧
    ruminConst3D * ∫ x : EuclideanSpace ℝ (Fin 3),
        LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ) ≤
      LiebThirring.kineticEnergy γ := by
  obtain ⟨φ, lam, hlam_nn, hφ_norm, _, hφ_orth, _, _, _, hquad⟩ :=
    LiebThirring.exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  let c : ℝ := Real.sqrt ((6 * Real.pi ^ 2)⁻¹)
  have hc_pos : 0 < c := by dsimp [c]; have := Real.pi_pos; positivity
  have hc_const : (9 / 35 : ℝ) * c ^ (-(4 / 3 : ℝ)) = ruminConst3D := by
    rw [ruminConst3D_def]
    dsimp [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (-(4 / 3 : ℝ)) = -(2 / 3 : ℝ) by norm_num,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  have hrho_meas : AEMeasurable (LiebThirring.oneBodyDensity γ) volume :=
    (LiebThirring.integrable_oneBodyDensity hγ_pos hγ_tr).aemeasurable
  let μ : Measure R3 := volume
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hG_meas : AEMeasurable (fun q : ℝ × R3 ↦
      ENNReal.ofReal ((max 0 (Real.sqrt (LiebThirring.oneBodyDensity γ q.2) -
        c * q.1 ^ (3 / 4 : ℝ))) ^ 2)) (ν.prod μ) := by
    have h1 : AEMeasurable (fun q : ℝ × R3 ↦ Real.sqrt (LiebThirring.oneBodyDensity γ q.2))
        (ν.prod μ) :=
      Real.continuous_sqrt.measurable.comp_aemeasurable
        (hrho_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd))
    have h2 : Measurable (fun q : ℝ × R3 ↦ c * q.1 ^ (3 / 4 : ℝ)) :=
      measurable_const.mul
        ((Real.continuous_rpow_const (by norm_num)).measurable.comp measurable_fst)
    exact ((measurable_const.aemeasurable.max (h1.sub h2.aemeasurable)).pow_const 2).ennreal_ofReal
  have hlhs_eq :
      (∫⁻ e in Ioi (0 : ℝ), ∫⁻ x : R3,
        ENNReal.ofReal ((max 0 (Real.sqrt (LiebThirring.oneBodyDensity γ x) -
          c * e ^ (3 / 4 : ℝ))) ^ 2)) =
      ENNReal.ofReal ruminConst3D *
        ∫⁻ x : R3, ENNReal.ofReal (LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ)) := by
    rw [lintegral_lintegral_swap hG_meas]
    have hinner (x : R3) :
        (∫⁻ e in Ioi (0 : ℝ),
          ENNReal.ofReal ((max 0 (Real.sqrt (LiebThirring.oneBodyDensity γ x) -
            c * e ^ (3 / 4 : ℝ))) ^ 2)) =
        ENNReal.ofReal ruminConst3D *
          ENNReal.ofReal (LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ)) := by
      rw [integral_rumin_threshold hc_pos (LiebThirring.oneBodyDensity_nonneg γ x), hc_const,
        ENNReal.ofReal_mul ruminConst3D_pos.le]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hrhs_eq :
      (∫⁻ e in Ioi (0 : ℝ),
        ∑' n : ℕ, ENNReal.ofReal (lam n) *
          ∫⁻ p in (ball (0 : R3) (Real.sqrt e))ᶜ,
            ‖(Lp.bochnerPlancherelEquiv R3 ℂ (φ n)) p‖ₑ ^ 2) =
      LiebThirring.kineticEnergyENorm γ := by
    let F := Lp.bochnerPlancherelEquiv R3 ℂ
    have hmeas_n (n : ℕ) : AEMeasurable (fun q : ℝ × R3 ↦
        ((ball (0 : R3) (Real.sqrt q.1))ᶜ).indicator
          (fun p ↦ ‖(F (φ n)) p‖ₑ ^ 2) q.2) (ν.prod μ) := by
      have hset : MeasurableSet {q : ℝ × R3 | Real.sqrt q.1 ≤ ‖q.2‖} :=
        measurableSet_le (Real.continuous_sqrt.measurable.comp measurable_fst)
          (continuous_norm.measurable.comp measurable_snd)
      have hfun : (fun q : ℝ × R3 ↦ ((ball (0 : R3) (Real.sqrt q.1))ᶜ).indicator
            (fun p ↦ ‖(F (φ n)) p‖ₑ ^ 2) q.2) =
          {q : ℝ × R3 | Real.sqrt q.1 ≤ ‖q.2‖}.indicator (fun q ↦ ‖(F (φ n)) q.2‖ₑ ^ 2) := by
        ext ⟨e, p⟩
        by_cases h : Real.sqrt e ≤ ‖p‖
        · have hp : p ∈ (ball (0 : R3) (Real.sqrt e))ᶜ := by
            simpa [Metric.mem_ball, dist_zero_right] using h
          simp [hp, h]
        · have hp : p ∉ (ball (0 : R3) (Real.sqrt e))ᶜ := by
            simpa [Metric.mem_ball, dist_zero_right] using h
          simp [hp, h]
      rw [hfun]
      exact (((Lp.aestronglyMeasurable (F (φ n))).eNorm.pow_const 2).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).indicator hset
    have hswap (n : ℕ) :
        (∫⁻ e in Ioi (0 : ℝ), ∫⁻ p in (ball (0 : R3) (Real.sqrt e))ᶜ, ‖(F (φ n)) p‖ₑ ^ 2) =
        ∫⁻ p : R3, ENNReal.ofReal (‖p‖ ^ 2) * ‖(F (φ n)) p‖ₑ ^ 2 := by
      have h1 : (∫⁻ e in Ioi (0 : ℝ),
            ∫⁻ p in (ball (0 : R3) (Real.sqrt e))ᶜ, ‖(F (φ n)) p‖ₑ ^ 2) =
          ∫⁻ e in Ioi (0 : ℝ), ∫⁻ p : R3,
            ((ball (0 : R3) (Real.sqrt e))ᶜ).indicator (fun p ↦ ‖(F (φ n)) p‖ₑ ^ 2) p := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun e _ ↦ ?_
        rw [lintegral_indicator isOpen_ball.measurableSet.compl]
      rw [h1, lintegral_lintegral_swap (hmeas_n n)]
      refine lintegral_congr fun p ↦ ?_
      have hcongr_e :
          (∫⁻ e in Ioi (0 : ℝ),
            ((ball (0 : R3) (Real.sqrt e))ᶜ).indicator (fun p ↦ ‖(F (φ n)) p‖ₑ ^ 2) p) =
          ∫⁻ e in Ioc (0 : ℝ) (‖p‖ ^ 2), ‖(F (φ n)) p‖ₑ ^ 2 := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext e
        by_cases he0 : 0 < e
        · have hiff : p ∈ (ball (0 : R3) (Real.sqrt e))ᶜ ↔ e ≤ ‖p‖ ^ 2 := by
            rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt,
              Real.sqrt_le_left (norm_nonneg p)]
          by_cases hle : e ≤ ‖p‖ ^ 2
          · simp [he0, hle, hiff.mpr hle]
          · simp [he0, hle, mt hiff.mp hle]
        · simp [he0]
      rw [hcongr_e, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    rw [lintegral_tsum fun n ↦ ?_]
    · rw [LiebThirring.kineticEnergyENorm_eq_tsum_fourier hγ_pos hγ_tr hlam_nn hφ_norm hφ_orth
        hquad]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap n]
    · refine ((hmeas_n n).lintegral_prod_right'.congr ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with e _
      exact lintegral_indicator isOpen_ball.measurableSet.compl (fun p ↦ ‖(F (φ n)) p‖ₑ ^ 2)
  have hmain_enn :
      ENNReal.ofReal ruminConst3D *
          (∫⁻ x : R3, ENNReal.ofReal (LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ))) ≤
        LiebThirring.kineticEnergyENorm γ := by
    rw [← hlhs_eq, ← hrhs_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with e he
    exact rumin_cutoff_density_bound hγ_pos hγ_le hγ_tr hlam_nn hφ_norm hφ_orth hquad he
  have hlt_top :
      (∫⁻ x : R3, ENNReal.ofReal (LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ))) < ∞ := by
    have hmul_lt : ENNReal.ofReal ruminConst3D *
        (∫⁻ x : R3, ENNReal.ofReal (LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ))) < ∞ :=
      hmain_enn.trans_lt hγ_kin.lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ruminConst3D_pos).ne'] at hmul_lt
    exact lt_irrefl _ hmul_lt
  have hint : Integrable (fun x : R3 ↦ LiebThirring.oneBodyDensity γ x ^ (5 / 3 : ℝ)) volume := by
    refine ⟨((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).comp_aestronglyMeasurable
      (LiebThirring.integrable_oneBodyDensity hγ_pos hγ_tr).aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦
      Real.rpow_nonneg (LiebThirring.oneBodyDensity_nonneg γ x) _)]
    exact hlt_top
  refine ⟨hint, ?_⟩
  have hreal := ENNReal.toReal_mono hγ_kin hmain_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ruminConst3D_pos.le,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ Real.rpow_nonneg (LiebThirring.oneBodyDensity_nonneg γ x) _),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      Real.rpow_nonneg (LiebThirring.oneBodyDensity_nonneg γ x) _),
    ← LiebThirring.kineticEnergy_def] at hreal
  exact hreal

private lemma spinDiagonalBlock_le_one {q : ℕ} (σ : Fin q)
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure R3 q) →L[ℂ] Lp ℂ 2 (LiebThirring.spinMeasure R3 q)}
    (hγ_le : γ ≤ 1) :
    LiebThirring.spinDiagonalBlock σ γ ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  have heq : (1 : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)) -
      LiebThirring.spinDiagonalBlock σ γ =
      (LiebThirring.spinEmbedCLM (E := R3) (q := q) σ).adjoint ∘L (1 - γ) ∘L
        LiebThirring.spinEmbedCLM (E := R3) (q := q) σ := by
    rw [LiebThirring.adjoint_spinEmbedCLM, LiebThirring.spinDiagonalBlock_def]
    ext f
    simp [ContinuousLinearMap.comp_apply, sub_apply,
      LiebThirring.spinSliceCLM_spinEmbedCLM_self]
  rw [heq, ← ContinuousLinearMap.comp_assoc]
  exact (ContinuousLinearMap.le_def.mp hγ_le).adjoint_conj _

private lemma sum_rpow_five_thirds_le {q : ℕ} (a : Fin q → ℝ)
    (ha : ∀ σ, 0 ≤ a σ) :
    (∑ σ : Fin q, a σ) ^ (5 / 3 : ℝ) ≤
      (q : ℝ) ^ (2 / 3 : ℝ) * ∑ σ : Fin q, a σ ^ (5 / 3 : ℝ) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin q)) a
    (by norm_num : (1 : ℝ) ≤ 5 / 3)
  have h1 : (∑ σ : Fin q, |a σ|) = ∑ σ : Fin q, a σ :=
    Finset.sum_congr rfl fun σ _ ↦ abs_of_nonneg (ha σ)
  have h2 : (∑ σ : Fin q, |a σ| ^ (5 / 3 : ℝ)) = ∑ σ : Fin q, a σ ^ (5 / 3 : ℝ) :=
    Finset.sum_congr rfl fun σ _ ↦ by rw [abs_of_nonneg (ha σ)]
  rw [h1, h2, Finset.card_univ, Fintype.card_fin,
    show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] at h
  exact h

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Rumin's 3D Lieb–Thirring kinetic energy inequality (spin $q$)**: for every $q \ge 1$ and
admissible $q$-spin density matrix $\gamma \in \mathfrak{Q}$,
$\rho_\gamma^{5/3} \in L^1(\mathbb{R}^3)$ and
$\frac{c_{\mathrm{R}}}{2 q^{2/3}} \int \rho_\gamma(x)^{5/3}\,dx \le T(\gamma)$. -/
theorem liebThirring_kinetic_spin {q : ℕ} (hq : 1 ≤ q)
    {γ : Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (LiebThirring.spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : LiebThirring.IsAdmissibleDensityMatrix γ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)) volume ∧
    ((1 / 2 : ℝ) * ruminConst3D * (q : ℝ) ^ (-(2 / 3 : ℝ))) *
        ∫ x : EuclideanSpace ℝ (Fin 3),
          LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ) ≤
      LiebThirring.spinKineticEnergy γ := by
  obtain ⟨hγ_pos, hγ_le, hγ_tr, hγ_kin⟩ := (LiebThirring.isAdmissibleDensityMatrix_iff γ).mp hγ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_kin_ne_top : (∑ σ : Fin q,
      LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock σ γ)) ≠ ∞ := by
    rw [LiebThirring.spinKineticEnergyENorm_def] at hγ_kin
    intro htop
    apply hγ_kin
    rw [htop, ENNReal.mul_top (by norm_num)]
  have hblock (σ : Fin q) :
      Integrable (fun x : R3 ↦
        LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) x ^ (5 / 3 : ℝ)) volume ∧
      ruminConst3D * ∫ x : R3,
          LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) x ^ (5 / 3 : ℝ) ≤
        LiebThirring.kineticEnergy (LiebThirring.spinDiagonalBlock σ γ) := by
    have htr_σ : (LiebThirring.spinDiagonalBlock σ γ).nuclearENorm ≠ ∞ :=
      ((LiebThirring.nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
    have hkin_σ : LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock σ γ) ≠ ∞ := by
      have hle : LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock σ γ) ≤
          ∑ τ : Fin q, LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock τ γ) :=
        Finset.single_le_sum
          (f := fun τ : Fin q ↦
            LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock τ γ))
          (fun _ _ ↦ bot_le) (Finset.mem_univ σ)
      exact (hle.trans_lt hsum_kin_ne_top.lt_top).ne
    exact liebThirring_kinetic_singleSpin
      (LiebThirring.spinDiagonalBlock_nonneg σ hγ_pos)
      (spinDiagonalBlock_le_one σ hγ_le) htr_σ hkin_σ
  have hdom_int : Integrable (fun x : R3 ↦
      (q : ℝ) ^ (2 / 3 : ℝ) * ∑ σ : Fin q,
        LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) x ^ (5 / 3 : ℝ)) volume :=
    (integrable_finset_sum_real Finset.univ fun σ _ ↦ (hblock σ).1).const_mul _
  have hint : Integrable
      (fun x : R3 ↦ LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)) volume := by
    refine hdom_int.mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).comp_aestronglyMeasurable
        (LiebThirring.integrable_spinOneBodyDensity hγ_pos hγ_tr).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (LiebThirring.spinOneBodyDensity_nonneg γ x) _),
      LiebThirring.spinOneBodyDensity_def]
    exact sum_rpow_five_thirds_le _ fun σ ↦ LiebThirring.oneBodyDensity_nonneg _ x
  refine ⟨hint, ?_⟩
  have hint_le : (∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)) ≤
      (q : ℝ) ^ (2 / 3 : ℝ) * ∑ σ : Fin q,
        ∫ x : R3, LiebThirring.oneBodyDensity
          (LiebThirring.spinDiagonalBlock σ γ) x ^ (5 / 3 : ℝ) := by
    rw [← integral_finset_sum_real Finset.univ fun σ _ ↦ (hblock σ).1, ← integral_const_mul]
    refine integral_mono hint hdom_int fun x ↦ ?_
    rw [LiebThirring.spinOneBodyDensity_def]
    exact sum_rpow_five_thirds_le _ fun σ ↦ LiebThirring.oneBodyDensity_nonneg _ x
  have hspin_kin : LiebThirring.spinKineticEnergy γ =
      (1 / 2 : ℝ) * ∑ σ : Fin q,
        LiebThirring.kineticEnergy (LiebThirring.spinDiagonalBlock σ γ) := by
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
      simp [ENNReal.toReal_inv]
    rw [LiebThirring.spinKineticEnergy_def, LiebThirring.spinKineticEnergyENorm_def,
      ENNReal.toReal_mul, hhalf,
      ENNReal.toReal_sum fun σ _ ↦ by
        have hle : LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock σ γ) ≤
            ∑ τ : Fin q, LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock τ γ) :=
          Finset.single_le_sum
            (f := fun τ : Fin q ↦
              LiebThirring.kineticEnergyENorm (LiebThirring.spinDiagonalBlock τ γ))
            (fun _ _ ↦ bot_le) (Finset.mem_univ σ)
        exact (hle.trans_lt hsum_kin_ne_top.lt_top).ne]
    simp [LiebThirring.kineticEnergy_def]
  have hsum_bd : ruminConst3D * (∑ σ : Fin q,
        ∫ x : R3, LiebThirring.oneBodyDensity
          (LiebThirring.spinDiagonalBlock σ γ) x ^ (5 / 3 : ℝ)) ≤
      ∑ σ : Fin q, LiebThirring.kineticEnergy (LiebThirring.spinDiagonalBlock σ γ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ ↦ (hblock σ).2
  have hq_cancel : (q : ℝ) ^ (-(2 / 3 : ℝ)) * (q : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]
  rw [hspin_kin]
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (show 0 ≤ (1 / 2 : ℝ) * ruminConst3D * (q : ℝ) ^ (-(2 / 3 : ℝ)) by
      have := ruminConst3D_pos; positivity)
  calc ((1 / 2 : ℝ) * ruminConst3D * (q : ℝ) ^ (-(2 / 3 : ℝ))) *
          ∫ x : R3, LiebThirring.spinOneBodyDensity γ x ^ (5 / 3 : ℝ)
      ≤ ((1 / 2 : ℝ) * ruminConst3D * (q : ℝ) ^ (-(2 / 3 : ℝ))) *
          ((q : ℝ) ^ (2 / 3 : ℝ) * ∑ σ : Fin q,
            ∫ x : R3, LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) x ^
              (5 / 3 : ℝ)) := hmul
    _ = (1 / 2 : ℝ) * (ruminConst3D * ∑ σ : Fin q,
          ∫ x : R3, LiebThirring.oneBodyDensity (LiebThirring.spinDiagonalBlock σ γ) x ^
            (5 / 3 : ℝ)) := by
          have : (q : ℝ) ^ (-(2 / 3 : ℝ)) * (q : ℝ) ^ (2 / 3 : ℝ) = 1 := hq_cancel
          calc _ = (1 / 2 : ℝ) * ruminConst3D *
                  ((q : ℝ) ^ (-(2 / 3 : ℝ)) * (q : ℝ) ^ (2 / 3 : ℝ)) *
                  ∑ σ : Fin q, ∫ x : R3,
                    LiebThirring.oneBodyDensity
                      (LiebThirring.spinDiagonalBlock σ γ) x ^ (5 / 3 : ℝ) := by
                ring
            _ = _ := by rw [this]; ring
    _ ≤ (1 / 2 : ℝ) * ∑ σ : Fin q,
          LiebThirring.kineticEnergy (LiebThirring.spinDiagonalBlock σ γ) :=
        mul_le_mul_of_nonneg_left hsum_bd (by norm_num)

end RuminLiebThirring

/-! ### 2. Quantitative 3D Bathtub Stability Inequality -/

section BathtubStability

/-- Single-spin semiclassical kinetic constant
$c_1 = \frac{3}{10}(6\pi^2)^{2/3} = 2^{2/3} c_{\mathrm{TF}}$. -/
def bathtubKineticConst : ℝ := (3 / 10 : ℝ) * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `bathtubKineticConst`. -/
theorem bathtubKineticConst_def :
    bathtubKineticConst = (3 / 10 : ℝ) * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
  rw [bathtubKineticConst]

/-- Exact relation `bathtubKineticConst = 2 ^ (2 / 3) * thomasFermiKineticConst`. -/
theorem bathtubKineticConst_eq :
    bathtubKineticConst = (2 : ℝ) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst := by
  rw [bathtubKineticConst_def, LiebThirring.thomasFermiKineticConst_def,
    show (6 * Real.pi ^ 2 : ℝ) = 2 * (3 * Real.pi ^ 2) by ring,
    Real.mul_rpow (by norm_num) (by positivity)]
  ring

/-- Explicit quantitative stability constant in the 3D bathtub inequality:
$c_{\mathrm{stab}} = \frac{3\pi^2}{56 (6\pi^2)^{1/3}}$. -/
def bathtubStabConst : ℝ := (3 * Real.pi ^ 2) / (56 * (6 * Real.pi ^ 2) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `bathtubStabConst`. -/
theorem bathtubStabConst_def :
    bathtubStabConst = (3 * Real.pi ^ 2) / (56 * (6 * Real.pi ^ 2) ^ (1 / 3 : ℝ)) := by
  rw [bathtubStabConst]

/-- Positivity of `bathtubStabConst`. -/
theorem bathtubStabConst_pos : 0 < bathtubStabConst := by
  rw [bathtubStabConst_def]
  have := Real.pi_pos
  positivity

private lemma integral_norm_sq_ball_R3 {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in ball (0 : R3) R, ‖p‖ ^ 2 = (4 / 5 : ℝ) * Real.pi * R ^ 5 := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [Metric.ball_zero]
  · let f : ℝ → ℝ := (Iio R).indicator fun r ↦ r ^ 2
    have hind : (∫ p in ball (0 : R3) R, ‖p‖ ^ 2) = ∫ p : R3, f ‖p‖ := by
      rw [← integral_indicator isOpen_ball.measurableSet]
      congr 1; ext p
      simp [f, Metric.mem_ball, dist_zero_right, indicator]
    rw [hind, MeasureTheory.integral_fun_norm_addHaar (volume : Measure R3) f]
    have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    have hvol : (volume : Measure R3).real (ball (0 : R3) 1) = (4 / 3 : ℝ) * Real.pi := by
      simpa using volume_ball_R3_real zero_le_one
    have hrad : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = R ^ 5 / 5 := by
      have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = ∫ r in Ioo (0 : ℝ) R, r ^ 4 := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
        congr 1; ext r
        by_cases hr0 : 0 < r
        · by_cases hrR : r < R
          · simp only [Set.mem_Ioi, Set.mem_Ioo, hr0, hrR, and_self, indicator_of_mem, f,
              Set.mem_Iio, smul_eq_mul]
            ring
          · simp [f, hr0, hrR]
        · simp [f, hr0]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
        integral_pow]
      norm_num
    rw [hfin, hvol, hrad]
    simp only [smul_eq_mul]
    ring

/-- **Quantitative 3D bathtub stability inequality**: for any measurable
$f : \mathbb{R}^3 \to [0, 1]$ with $f$ and $\|p\|^2 f(p)$ integrable, setting
$r = (2\pi)^{-3}\int f$ and $d = (2\pi)^{-3}\int f(1 - f)$, we have
$$c_{\mathrm{stab}}\, d^2 \le r^{1/3}
  \left(\frac{1}{(2\pi)^3}\int_{\mathbb{R}^3} \frac{1}{2}\|p\|^2 f(p)\,dp -
    c_1 r^{5/3}\right).$$ -/
theorem bathtub_kinetic_stability {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bd : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (hf_int : Integrable f volume)
    (hf_kin : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ 2 * f p) volume) :
    let r := (2 * Real.pi) ^ (-3 : ℝ) * ∫ p, f p
    let d := (2 * Real.pi) ^ (-3 : ℝ) * ∫ p, f p * (1 - f p)
    bathtubStabConst * d ^ 2 ≤
      r ^ (1 / 3 : ℝ) *
        (((2 * Real.pi) ^ (-3 : ℝ) * ∫ p, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) -
          bathtubKineticConst * r ^ (5 / 3 : ℝ)) := by
  intro r d
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc2pi_pos : 0 < (2 * Real.pi) ^ (-3 : ℝ) := by positivity
  have hc2pi_eq : (2 * Real.pi) ^ (-3 : ℝ) = (8 * Real.pi ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  have hr_nn : 0 ≤ r := mul_nonneg hc2pi_pos.le (integral_nonneg fun p ↦ (hf_bd p).1)
  have hf1f_int : Integrable (fun p : R3 ↦ f p * (1 - f p)) volume := by
    refine hf_int.mono' (hf_meas.mul (aestronglyMeasurable_const.sub hf_meas)) ?_
    filter_upwards with p
    have h1 := (hf_bd p).1
    have h2 := (hf_bd p).2
    rw [Real.norm_of_nonneg (mul_nonneg h1 (sub_nonneg.mpr h2))]
    nlinarith
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hint0 : ∫ p : R3, f p = 0 := by
      have : (2 * Real.pi) ^ (-3 : ℝ) * ∫ p, f p = 0 := hr0.symm
      exact (mul_eq_zero.mp this).resolve_left hc2pi_pos.ne'
    have hfae : f =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun p ↦ (hf_bd p).1) hf_int).mp hint0
    have hd0 : d = 0 := by
      dsimp [d]
      have hzero : ∫ p : R3, f p * (1 - f p) = 0 := by
        rw [integral_congr_ae (hfae.mono fun p hp ↦
          show f p * (1 - f p) = 0 by simp [hp]), integral_zero]
      rw [hzero, mul_zero]
    rw [hd0, ← hr0, zero_pow (by decide), mul_zero,
      Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul]
  · let pF : ℝ := (6 * Real.pi ^ 2 * r) ^ (1 / 3 : ℝ)
    have hpF_pos : 0 < pF := by positivity
    have hpF3 : pF ^ 3 = 6 * Real.pi ^ 2 * r := by
      dsimp [pF]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
    let BF : Set R3 := ball (0 : R3) pF
    have hBF_meas : MeasurableSet BF := isOpen_ball.measurableSet
    have hBF_vol : (2 * Real.pi) ^ (-3 : ℝ) * (volume : Measure R3).real BF = r := by
      rw [volume_ball_R3_real hpF_pos.le, hpF3, hc2pi_eq]
      field_simp [hpi.ne']
      ring
    have hBF_kin : (2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BF, (1 / 2 : ℝ) * ‖p‖ ^ 2 =
        bathtubKineticConst * r ^ (5 / 3 : ℝ) := by
      rw [integral_const_mul, integral_norm_sq_ball_R3 hpF_pos.le, hc2pi_eq,
        bathtubKineticConst_def]
      have hpF5 : pF ^ 5 = (6 * Real.pi ^ 2) ^ (5 / 3 : ℝ) * r ^ (5 / 3 : ℝ) := by
        dsimp [pF]
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity),
          show (1 / 3 : ℝ) * ((5 : ℕ) : ℝ) = 5 / 3 by norm_num,
          Real.mul_rpow (by positivity) hr_pos.le]
      have h6pow : (6 * Real.pi ^ 2) ^ (5 / 3 : ℝ) =
          (6 * Real.pi ^ 2) * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
        rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
      rw [hpF5, h6pow]
      field_simp [hpi.ne']
      ring
    let d_minus : ℝ := (2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BF, (1 - f p)
    let d_plus : ℝ := (2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BFᶜ, f p
    have hd_eq : d_minus = d_plus := by
      have hsplit_f : ∫ p : R3, f p = (∫ p in BF, f p) + ∫ p in BFᶜ, f p :=
        (integral_add_compl hBF_meas hf_int).symm
      have hsub_int : ∫ p in BF, (1 - f p) = (volume : Measure R3).real BF - ∫ p in BF, f p := by
        rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hf_int.integrableOn,
          setIntegral_const, smul_eq_mul, mul_one]
      dsimp [d_minus, d_plus]
      rw [hsub_int, mul_sub, hBF_vol]
      dsimp [r]
      rw [hsplit_f, mul_add]
      ring
    have hd_plus_nn : 0 ≤ d_plus :=
      mul_nonneg hc2pi_pos.le (setIntegral_nonneg hBF_meas.compl fun p _ ↦ (hf_bd p).1)
    have hd_plus_le_r : d_plus ≤ r := by
      rw [← hd_eq]
      dsimp [d_minus]
      have hle : ∫ p in BF, (1 - f p) ≤ ∫ _ in BF, (1 : ℝ) :=
        setIntegral_mono_on
          ((integrableOn_const measure_ball_lt_top.ne).sub hf_int.integrableOn)
          (integrableOn_const measure_ball_lt_top.ne) hBF_meas fun p _ ↦ by linarith [(hf_bd p).1]
      rw [setIntegral_const, smul_eq_mul, mul_one] at hle
      calc (2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BF, (1 - f p)
          ≤ (2 * Real.pi) ^ (-3 : ℝ) * (volume : Measure R3).real BF :=
            mul_le_mul_of_nonneg_left hle hc2pi_pos.le
        _ = r := hBF_vol
    have hd_le : d ≤ 2 * d_plus := by
      have hsplit_d : ∫ p : R3, f p * (1 - f p) =
          (∫ p in BF, f p * (1 - f p)) + ∫ p in BFᶜ, f p * (1 - f p) :=
        (integral_add_compl hBF_meas hf1f_int).symm
      have h1 : ∫ p in BF, f p * (1 - f p) ≤ ∫ p in BF, (1 - f p) :=
        setIntegral_mono_on hf1f_int.integrableOn
          ((integrableOn_const measure_ball_lt_top.ne).sub hf_int.integrableOn) hBF_meas
          fun p _ ↦ by nlinarith [(hf_bd p).1, (hf_bd p).2]
      have h2 : ∫ p in BFᶜ, f p * (1 - f p) ≤ ∫ p in BFᶜ, f p :=
        setIntegral_mono_on hf1f_int.integrableOn hf_int.integrableOn hBF_meas.compl
          fun p _ ↦ by nlinarith [(hf_bd p).1, (hf_bd p).2]
      have h3 : d ≤ d_minus + d_plus := by
        dsimp [d, d_minus, d_plus]
        rw [hsplit_d, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hc2pi_pos.le)
          (mul_le_mul_of_nonneg_left h2 hc2pi_pos.le)
      linarith [hd_eq]
    have hdelta_ge :
        (2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BFᶜ, (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p ≤
        ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p : R3, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) -
          bathtubKineticConst * r ^ (5 / 3 : ℝ) := by
      have hhalf_kin_int : Integrable (fun p : R3 ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) volume := by
        simpa [mul_assoc] using hf_kin.const_mul (1 / 2 : ℝ)
      have hsplit_k : ∫ p : R3, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p =
          (∫ p in BF, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) +
          ∫ p in BFᶜ, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p :=
        (integral_add_compl hBF_meas hhalf_kin_int).symm
      have hBF_sub : (∫ p in BF, (1 / 2 : ℝ) * ‖p‖ ^ 2) -
          (∫ p in BF, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) ≤
          (1 / 2 : ℝ) * pF ^ 2 * ∫ p in BF, (1 - f p) := by
        have hint1 : IntegrableOn (fun p : R3 ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) BF volume :=
          (continuous_const.mul (continuous_norm.pow 2)).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 pF) |>.mono_set ball_subset_closedBall
        rw [← integral_sub hint1 hhalf_kin_int.integrableOn, ← integral_const_mul]
        refine setIntegral_mono_on (hint1.sub hhalf_kin_int.integrableOn)
          (((integrableOn_const measure_ball_lt_top.ne).sub hf_int.integrableOn).const_mul _)
          hBF_meas fun p hp ↦ ?_
        have hlt : ‖p‖ < pF := by simpa [BF, Metric.mem_ball, dist_zero_right] using hp
        have hsq_le : ‖p‖ ^ 2 ≤ pF ^ 2 := pow_le_pow_left₀ (norm_nonneg p) hlt.le 2
        have h1f : 0 ≤ 1 - f p := sub_nonneg.mpr (hf_bd p).2
        have hfac : (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p =
            (1 / 2 : ℝ) * ‖p‖ ^ 2 * (1 - f p) := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) h1f
      have hBFc_eq : ∫ p in BFᶜ, (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p =
          (∫ p in BFᶜ, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) -
          (1 / 2 : ℝ) * pF ^ 2 * ∫ p in BFᶜ, f p := by
        have hfun : (fun p : R3 ↦ (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p) =
            fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p - (1 / 2 : ℝ) * pF ^ 2 * f p := by
          ext p; ring
        rw [hfun, integral_sub hhalf_kin_int.integrableOn (hf_int.integrableOn.const_mul _),
          integral_const_mul]
      rw [hBFc_eq, ← hBF_kin]
      have hmul_sub := mul_le_mul_of_nonneg_left hBF_sub hc2pi_pos.le
      have hmul_split : (2 * Real.pi) ^ (-3 : ℝ) * ∫ p : R3, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p =
          (2 * Real.pi) ^ (-3 : ℝ) * (∫ p in BF, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) +
          (2 * Real.pi) ^ (-3 : ℝ) * (∫ p in BFᶜ, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) := by
        rw [hsplit_k, mul_add]
      have hcancel : (2 * Real.pi) ^ (-3 : ℝ) * ((1 / 2 : ℝ) * pF ^ 2 * ∫ p in BF, (1 - f p)) =
          (2 * Real.pi) ^ (-3 : ℝ) * ((1 / 2 : ℝ) * pF ^ 2 * ∫ p in BFᶜ, f p) := by
        have : (1 / 2 : ℝ) * pF ^ 2 * d_minus = (1 / 2 : ℝ) * pF ^ 2 * d_plus := by rw [hd_eq]
        dsimp [d_minus, d_plus] at this
        linarith
      rw [mul_sub] at hmul_sub ⊢
      have hA : ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BF, (1 / 2 : ℝ) * ‖p‖ ^ 2) -
          ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BF, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) ≤
          (2 * Real.pi) ^ (-3 : ℝ) * ((1 / 2 : ℝ) * pF ^ 2 * ∫ p in BFᶜ, f p) := by
        linarith [hmul_sub, hcancel]
      linarith [hA, hmul_split]
    let R : ℝ := (pF ^ 3 + 3 * Real.pi ^ 2 * d_plus) ^ (1 / 3 : ℝ)
    have hR_pos : 0 < R := by positivity
    have hR3 : R ^ 3 = pF ^ 3 + 3 * Real.pi ^ 2 * d_plus := by
      dsimp [R]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      norm_num
    have hpF_le_R : pF ≤ R := by
      have h1 : pF ^ 3 ≤ R ^ 3 := by rw [hR3]; nlinarith [hd_plus_nn]
      by_contra hlt; push Not at hlt
      have : R ^ 3 < pF ^ 3 := pow_lt_pow_left₀ hlt hR_pos.le (by decide)
      linarith
    have hR_le_2pF : R ≤ 2 * pF := by
      have h1 : R ^ 3 ≤ (2 * pF) ^ 3 := by
        rw [hR3, show (2 * pF) ^ 3 = 8 * pF ^ 3 by ring]
        nlinarith [hpF3, hd_plus_le_r, Real.pi_pos]
      by_contra hgt; push Not at hgt
      have : (2 * pF) ^ 3 < R ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
      linarith
    have hR2_sub : 6 * Real.pi ^ 2 * d_plus / (7 * pF) ≤ R ^ 2 - pF ^ 2 := by
      have hfact : R ^ 3 - pF ^ 3 = (R - pF) * (R ^ 2 + R * pF + pF ^ 2) := by ring
      have hquad_le : R ^ 2 + R * pF + pF ^ 2 ≤ 7 * pF ^ 2 := by
        have h1 : R ^ 2 ≤ 4 * pF ^ 2 := by
          have := pow_le_pow_left₀ hR_pos.le hR_le_2pF 2; linarith
        have h2 : R * pF ≤ 2 * pF ^ 2 := by
          have := mul_le_mul_of_nonneg_right hR_le_2pF hpF_pos.le; linarith
        linarith
      have hsub_ge : 3 * Real.pi ^ 2 * d_plus ≤ (R - pF) * (7 * pF ^ 2) := by
        calc 3 * Real.pi ^ 2 * d_plus = R ^ 3 - pF ^ 3 := by linarith [hR3]
          _ = (R - pF) * (R ^ 2 + R * pF + pF ^ 2) := hfact
          _ ≤ (R - pF) * (7 * pF ^ 2) :=
            mul_le_mul_of_nonneg_left hquad_le (sub_nonneg.mpr hpF_le_R)
      rw [div_le_iff₀ (by positivity)]
      calc 6 * Real.pi ^ 2 * d_plus
          = 2 * (3 * Real.pi ^ 2 * d_plus) := by ring
        _ ≤ 2 * ((R - pF) * (7 * pF ^ 2)) := by linarith [hsub_ge]
        _ = (R - pF) * (2 * pF) * (7 * pF) := by ring
        _ ≤ (R - pF) * (R + pF) * (7 * pF) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith [hpF_le_R]) (sub_nonneg.mpr hpF_le_R)
        _ = (R ^ 2 - pF ^ 2) * (7 * pF) := by ring
    let BR : Set R3 := ball (0 : R3) R
    have hBR_meas : MeasurableSet BR := isOpen_ball.measurableSet
    have hBF_sub_BR : BF ⊆ BR := Metric.ball_subset_ball hpF_le_R
    have hBRc_sub_BFc : BRᶜ ⊆ BFᶜ := compl_subset_compl.mpr hBF_sub_BR
    have hshell_mass : d_plus / 2 ≤ (2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BRᶜ, f p := by
      have hdisj : Disjoint (BR \ BF) BRᶜ := disjoint_compl_right.mono_left Set.sdiff_subset
      have hunion : BFᶜ = (BR \ BF) ∪ BRᶜ := by
        ext p; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
        by_cases hpR : p ∈ BR
        · simp [hpR]
        · have hpF : p ∉ BF := fun h ↦ hpR (hBF_sub_BR h)
          simp [hpR, hpF]
      have hsplit_c : ∫ p in BFᶜ, f p = (∫ p in BR \ BF, f p) + ∫ p in BRᶜ, f p := by
        rw [hunion, setIntegral_union hdisj hBR_meas.compl hf_int.integrableOn
          hf_int.integrableOn]
      have hshell_le : ∫ p in BR \ BF, f p ≤ (volume : Measure R3).real (BR \ BF) := by
        have h1 : ∫ p in BR \ BF, f p ≤ ∫ _ in BR \ BF, (1 : ℝ) :=
          setIntegral_mono_on hf_int.integrableOn
            (integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne)
            (hBR_meas.diff hBF_meas) fun p _ ↦ (hf_bd p).2
        simpa [setIntegral_const] using h1
      have hshell_vol : (2 * Real.pi) ^ (-3 : ℝ) * (volume : Measure R3).real (BR \ BF) =
          d_plus / 2 := by
        rw [Measure.real_def, measure_sdiff hBF_sub_BR hBF_meas.nullMeasurableSet
          measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hBF_sub_BR)
          measure_ball_lt_top.ne, ← Measure.real_def, ← Measure.real_def,
          volume_ball_R3_real hR_pos.le, volume_ball_R3_real hpF_pos.le, hc2pi_eq]
        have hdiff3 : R ^ 3 - pF ^ 3 = 3 * Real.pi ^ 2 * d_plus := by linarith [hR3]
        have hfac : (4 / 3 : ℝ) * Real.pi * R ^ 3 - (4 / 3 : ℝ) * Real.pi * pF ^ 3 =
            (4 / 3 : ℝ) * Real.pi * (R ^ 3 - pF ^ 3) := by ring
        rw [hfac, hdiff3]
        field_simp [hpi.ne']
        ring
      have hmul_sh := mul_le_mul_of_nonneg_left hshell_le hc2pi_pos.le
      have hsplit_d : d_plus =
          (2 * Real.pi) ^ (-3 : ℝ) * (∫ p in BR \ BF, f p) +
          (2 * Real.pi) ^ (-3 : ℝ) * (∫ p in BRᶜ, f p) := by
        dsimp [d_plus]; rw [hsplit_c, mul_add]
      linarith
    have hout_ge :
        (1 / 2 : ℝ) * (R ^ 2 - pF ^ 2) * ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BRᶜ, f p) ≤
        (2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BFᶜ, (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p := by
      have hint_out : IntegrableOn (fun p : R3 ↦ (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p)
          BFᶜ volume := by
        have hfn : (fun p : R3 ↦ (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p) =
            fun p ↦ (1 / 2 : ℝ) * (‖p‖ ^ 2 * f p) - ((1 / 2 : ℝ) * pF ^ 2) * f p := by
          ext p; ring
        rw [hfn]
        exact (hf_kin.integrableOn.const_mul _).sub (hf_int.integrableOn.const_mul _)
      have h1 : (∫ p in BRᶜ, (1 / 2 : ℝ) * (R ^ 2 - pF ^ 2) * f p) ≤
          ∫ p in BRᶜ, (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p := by
        refine setIntegral_mono_on (hf_int.integrableOn.const_mul _)
          (hint_out.mono_set hBRc_sub_BFc) hBR_meas.compl fun p hp ↦ ?_
        have hge : R ≤ ‖p‖ := by simpa [BR, Metric.mem_ball, dist_zero_right] using hp
        have hsq_ge : R ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hge 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hsq_ge _) (by norm_num)) (hf_bd p).1
      have h2 : (∫ p in BRᶜ, (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p) ≤
          ∫ p in BFᶜ, (1 / 2 : ℝ) * (‖p‖ ^ 2 - pF ^ 2) * f p := by
        refine setIntegral_mono_set hint_out ?_ (ae_of_all _ fun p hp ↦ hBRc_sub_BFc hp)
        filter_upwards [ae_restrict_mem hBF_meas.compl] with p hp
        have hge : pF ≤ ‖p‖ := by simpa [BF, Metric.mem_ball, dist_zero_right] using hp
        have hsq_ge : pF ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ hpF_pos.le hge 2
        exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hsq_ge)) (hf_bd p).1
      rw [integral_const_mul] at h1
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hc2pi_pos.le
      calc (1 / 2 : ℝ) * (R ^ 2 - pF ^ 2) * ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BRᶜ, f p)
          = (2 * Real.pi) ^ (-3 : ℝ) * ((1 / 2 : ℝ) * (R ^ 2 - pF ^ 2) * ∫ p in BRᶜ, f p) := by
            ring
        _ ≤ _ := h3
    have hd_nn : 0 ≤ d := mul_nonneg hc2pi_pos.le
      (integral_nonneg fun p ↦ mul_nonneg (hf_bd p).1 (sub_nonneg.mpr (hf_bd p).2))
    have hdelta_dplus :
        (3 * Real.pi ^ 2 / (14 * pF)) * d_plus ^ 2 ≤
        ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p : R3, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) -
          bathtubKineticConst * r ^ (5 / 3 : ℝ) := by
      have hnonneg2 : 0 ≤ R ^ 2 - pF ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ hpF_pos.le hpF_le_R 2)
      have h1 : (1 / 2 : ℝ) * (6 * Real.pi ^ 2 * d_plus / (7 * pF)) * (d_plus / 2) ≤
          (1 / 2 : ℝ) * (R ^ 2 - pF ^ 2) * ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BRᶜ, f p) := by
        calc (1 / 2 : ℝ) * (6 * Real.pi ^ 2 * d_plus / (7 * pF)) * (d_plus / 2)
            ≤ (1 / 2 : ℝ) * (R ^ 2 - pF ^ 2) * (d_plus / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2_sub (by norm_num))
                (by positivity)
          _ ≤ (1 / 2 : ℝ) * (R ^ 2 - pF ^ 2) * ((2 * Real.pi) ^ (-3 : ℝ) * ∫ p in BRᶜ, f p) :=
              mul_le_mul_of_nonneg_left hshell_mass (mul_nonneg (by norm_num) hnonneg2)
      have hsimp : (1 / 2 : ℝ) * (6 * Real.pi ^ 2 * d_plus / (7 * pF)) * (d_plus / 2) =
          (3 * Real.pi ^ 2 / (14 * pF)) * d_plus ^ 2 := by
        field_simp [hpF_pos.ne']
        ring
      exact (hsimp ▸ h1).trans (hout_ge.trans hdelta_ge)
    have hd_sq : d ^ 2 ≤ 4 * d_plus ^ 2 := by
      have hsq := pow_le_pow_left₀ hd_nn hd_le 2
      linarith [show (2 * d_plus) ^ 2 = 4 * d_plus ^ 2 by ring]
    have hpF_split : pF = (6 * Real.pi ^ 2) ^ (1 / 3 : ℝ) * r ^ (1 / 3 : ℝ) := by
      dsimp [pF]
      exact Real.mul_rpow (by positivity) hr_pos.le
    have hcoeff_eq : bathtubStabConst =
        r ^ (1 / 3 : ℝ) * ((3 * Real.pi ^ 2 / (14 * pF)) * (1 / 4 : ℝ)) := by
      rw [bathtubStabConst_def, hpF_split]
      have hr13_ne : r ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
      have h613_ne : (6 * Real.pi ^ 2) ^ (1 / 3 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp [hr13_ne, h613_ne]
      ring
    calc bathtubStabConst * d ^ 2
        = r ^ (1 / 3 : ℝ) * ((3 * Real.pi ^ 2 / (14 * pF)) * (d ^ 2 / 4)) := by
          rw [hcoeff_eq]; ring
      _ ≤ r ^ (1 / 3 : ℝ) * ((3 * Real.pi ^ 2 / (14 * pF)) * d_plus ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hd_sq])
            (by positivity)) (Real.rpow_nonneg hr_pos.le _)
      _ ≤ r ^ (1 / 3 : ℝ) *
            (((2 * Real.pi) ^ (-3 : ℝ) * ∫ p : R3, (1 / 2 : ℝ) * ‖p‖ ^ 2 * f p) -
              bathtubKineticConst * r ^ (5 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdelta_dplus (Real.rpow_nonneg hr_pos.le _)

end BathtubStability

end PaperLib.Spectral

end
