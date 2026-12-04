/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# Logarithmic Asymptotic Expansions of the Complete Elliptic Integrals Near Modulus One

Develops the convergent logarithmic-analytic expansions of the complete elliptic integrals
$K(\sqrt{1 - m})$ and $E(\sqrt{1 - m})$ near the singular modulus $k = 1$
($m = 1 - k^2 \in (0, 1)$), in the form
$$
K(\sqrt{1 - m}) = P_K(m)\,\log m + Q_K(m), \qquad
E(\sqrt{1 - m}) = P_E(m)\,\log m + Q_E(m),
$$
where $P_K, Q_K, P_E, Q_E$ are holomorphic on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} :
|z| < 1\}$, real-valued on $(-1, 1)$, and real-analytic on $(-1, 1)$.

## Main declarations

- `PaperLib.EllipticIntegral.logExpansionCoeffC`, `PaperLib.EllipticIntegral.logExpansionBeta`,
  `PaperLib.EllipticIntegral.logExpansionCoeffD`: the squared Pochhammer-ratio coefficients
  $c_n = ((1/2)_n / n!)^2$, harmonic-shift weights $\beta_n$, and products $d_n = c_n \beta_n$.
- `PaperLib.EllipticIntegral.ellipticKSeriesP`, `PaperLib.EllipticIntegral.ellipticKSeriesQ`,
  `PaperLib.EllipticIntegral.ellipticESeriesP`, `PaperLib.EllipticIntegral.ellipticESeriesQ`:
  the four holomorphic coefficient functions on the unit disk, with `HasFPowerSeriesOnBall`,
  `AnalyticOnNhd`, real-valuedness on $(-1, 1)$, and
  `PaperLib.EllipticIntegral.ellipticKSeriesP_eq_ordinaryHypergeometric`.
- `PaperLib.EllipticIntegral.legendreK_sqrt_one_sub_eq`,
  `PaperLib.EllipticIntegral.legendreEc_sqrt_one_sub_eq`: exact logarithmic expansions for
  `TauCeti.Real.legendreK √(1 - m)` and `TauCeti.Real.legendreEc √(1 - m)` on $m \in (0, 1)$,
  together with the small-modulus bridge
  `PaperLib.EllipticIntegral.legendreK_eq_ellipticKSeriesP` and $m \to 0^+$ limit laws.
-/

public section

namespace PaperLib.EllipticIntegral

open Filter MeasureTheory Polynomial Set
open scoped Real Topology

noncomputable section

/-! ### 1. Log-Expansion Coefficients `c_n`, `β_n`, and `d_n` -/

/-- Squared normalized Pochhammer coefficient $c_n = ((1/2)_n / n!)^2$. -/
def logExpansionCoeffC (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) ^ 2

/-- Definitional unfolding of `PaperLib.EllipticIntegral.logExpansionCoeffC`. -/
theorem logExpansionCoeffC_def (n : ℕ) :
    logExpansionCoeffC n = ((ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ)) ^ 2 := by rfl

/-- At $n = 0$, $c_0 = 1$. -/
@[simp, grind =] theorem logExpansionCoeffC_zero : logExpansionCoeffC 0 = 1 := by
  simp [logExpansionCoeffC_def]

/-- At $n = 1$, $c_1 = 1 / 4$. -/
@[simp] theorem logExpansionCoeffC_one : logExpansionCoeffC 1 = 1 / 4 := by
  rw [logExpansionCoeffC_def]; norm_num

private lemma ascPochhammer_one_half_pos (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

/-- Every coefficient `logExpansionCoeffC n` is strictly positive. -/
theorem logExpansionCoeffC_pos (n : ℕ) : 0 < logExpansionCoeffC n :=
  logExpansionCoeffC_def n ▸
    sq_pos_of_pos (div_pos (ascPochhammer_one_half_pos n) (Nat.cast_pos.mpr n.factorial_pos))

/-- Recurrence $(n + 1)^2 c_{n+1} = (n + 1/2)^2 c_n$. -/
theorem logExpansionCoeffC_succ_mul (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * logExpansionCoeffC (n + 1) =
      ((n : ℝ) + 1 / 2) ^ 2 * logExpansionCoeffC n := by
  rw [logExpansionCoeffC_def, logExpansionCoeffC_def, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn1, hfac]; ring

/-- Uniform upper bound $c_n \le 1$ for all $n \in \mathbb{N}$. -/
theorem logExpansionCoeffC_le_one (n : ℕ) : logExpansionCoeffC n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := logExpansionCoeffC_succ_mul n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hc : 0 ≤ logExpansionCoeffC n := (logExpansionCoeffC_pos n).le
    have hmul : ((n : ℝ) + 1) ^ 2 * logExpansionCoeffC (n + 1) ≤ ((n : ℝ) + 1) ^ 2 * 1 := by
      rw [hrec]; nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- Identification of `logExpansionCoeffC n` with
`ordinaryHypergeometricCoefficient (1/2) (1/2) 1 n`. -/
theorem logExpansionCoeffC_eq_ordinaryHypergeometricCoefficient (n : ℕ) :
    logExpansionCoeffC n = ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) 1 n := by
  rw [logExpansionCoeffC_def, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- Complex cast of `logExpansionCoeffC n` equals the complex hypergeometric coefficient. -/
theorem ofReal_logExpansionCoeffC_eq_ordinaryHypergeometricCoefficient (n : ℕ) :
    (logExpansionCoeffC n : ℂ) =
      ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2) 1 n := by
  have hpoch : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) =
      (((ascPochhammer ℝ n).eval (1 / 2 : ℝ) : ℝ) : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [ascPochhammer_succ_eval, ih, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  rw [logExpansionCoeffC_def, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, hpoch]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast; field_simp [hfac]

/-- Harmonic-shift logarithmic weight $\beta_n$ defined recursively by $\beta_0 = -2\log 4$ and
$\beta_{n+1} = \beta_n + \frac{2}{(n + 1)(2n + 1)}$. -/
def logExpansionBeta : ℕ → ℝ
  | 0 => -2 * Real.log 4
  | n + 1 => logExpansionBeta n + 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))

/-- Base case $\beta_0 = -2\log 4$. -/
@[simp, grind =] theorem logExpansionBeta_zero : logExpansionBeta 0 = -2 * Real.log 4 := by rfl

/-- Step recurrence $\beta_{n+1} = \beta_n + \frac{2}{(n + 1)(2n + 1)}$. -/
@[simp, grind =] theorem logExpansionBeta_succ (n : ℕ) :
    logExpansionBeta (n + 1) =
      logExpansionBeta n + 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) := by rfl

/-- Evaluation at $n = 1$: $\beta_1 = 2 - 2\log 4$. -/
theorem logExpansionBeta_one : logExpansionBeta 1 = 2 - 2 * Real.log 4 := by
  rw [logExpansionBeta_succ, logExpansionBeta_zero]; norm_num; ring

/-- Linear-in-$n$ bound on $|\beta_n|$: $|\beta_n| \le 2\log 4 + 2n$. -/
theorem abs_logExpansionBeta_le (n : ℕ) :
    |logExpansionBeta n| ≤ 2 * Real.log 4 + 2 * (n : ℝ) := by
  induction n with
  | zero =>
    rw [logExpansionBeta_zero, abs_mul, abs_neg, abs_two,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]; simp
  | succ n ih =>
    rw [logExpansionBeta_succ, Nat.cast_succ]
    have hstep : 0 ≤ 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) := by positivity
    have hle : 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc |logExpansionBeta n + 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))|
        ≤ |logExpansionBeta n| + |2 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))| := abs_add_le _ _
      _ ≤ (2 * Real.log 4 + 2 * (n : ℝ)) + 2 := by rw [abs_of_nonneg hstep]; gcongr
      _ = 2 * Real.log 4 + 2 * ((n : ℝ) + 1) := by ring

/-- Combined coefficient $d_n = c_n \beta_n$ for the analytic series $Q_K$. -/
def logExpansionCoeffD (n : ℕ) : ℝ :=
  logExpansionCoeffC n * logExpansionBeta n

/-- Definitional unfolding of `PaperLib.EllipticIntegral.logExpansionCoeffD`. -/
theorem logExpansionCoeffD_def (n : ℕ) :
    logExpansionCoeffD n = logExpansionCoeffC n * logExpansionBeta n := by rfl

/-- At $n = 0$, $d_0 = -2\log 4$. -/
@[simp, grind =] theorem logExpansionCoeffD_zero : logExpansionCoeffD 0 = -2 * Real.log 4 := by
  simp [logExpansionCoeffD_def]

/-- At $n = 1$, $d_1 = (1 - \log 4) / 2$. -/
@[simp] theorem logExpansionCoeffD_one : logExpansionCoeffD 1 = (1 - Real.log 4) / 2 := by
  rw [logExpansionCoeffD_def, logExpansionCoeffC_one, logExpansionBeta_one]
  ring

/-- Linear-in-$n$ bound $|d_n| \le 2\log 4 + 2n$. -/
theorem abs_logExpansionCoeffD_le (n : ℕ) :
    |logExpansionCoeffD n| ≤ 2 * Real.log 4 + 2 * (n : ℝ) := by
  rw [logExpansionCoeffD_def, abs_mul, abs_of_pos (logExpansionCoeffC_pos n)]
  calc logExpansionCoeffC n * |logExpansionBeta n|
      ≤ 1 * |logExpansionBeta n| :=
        mul_le_mul_of_nonneg_right (logExpansionCoeffC_le_one n) (abs_nonneg _)
    _ = |logExpansionBeta n| := one_mul _
    _ ≤ 2 * Real.log 4 + 2 * (n : ℝ) := abs_logExpansionBeta_le n

/-! ### 2. Polynomial-Bound Power-Series Machinery on the Open Unit Disk -/

private lemma summable_succ_pow_mul_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * r ^ n := by
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  rcases eq_or_ne r 0 with rfl | hrne
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp [Finset.mem_singleton.not.mp hn]
  · have hshift : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * r ^ (n + 1) := by
      have h0 := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) 1).2
        (summable_pow_mul_geometric_of_norm_lt_one k hrn)
      exact h0.congr fun n ↦ by push_cast; rfl
    refine (hshift.mul_left r⁻¹).congr fun n ↦ ?_
    rw [pow_succ']; field_simp [hrne]

private lemma ofScalars_radius_ge_one_of_succ_pow {a : ℕ → ℂ} {C : ℝ} (k : ℕ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ k) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  have hs := (summable_succ_pow_mul_norm r.2 hr1 k).mul_left C
  refine FormalMultilinearSeries.le_radius_of_summable_norm _ (Summable.of_nonneg_of_le
    (fun _ ↦ by positivity) (fun n ↦ ?_) hs)
  rw [FormalMultilinearSeries.ofScalars_norm]
  calc ‖a n‖ * (r : ℝ) ^ n
      ≤ C * ((n : ℝ) + 1) ^ k * (r : ℝ) ^ n := mul_le_mul_of_nonneg_right (ha n) (by positivity)
    _ = C * (((n : ℝ) + 1) ^ k * (r : ℝ) ^ n) := by ring

private lemma hasFPowerSeriesOnBall_of_radius_ge_one {a : ℕ → ℂ}
    (hrad : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  have h := ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hsum : (FormalMultilinearSeries.ofScalars ℂ a).sum = fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n := by
    ext z
    simp only [FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rwa [hsum] at h

private lemma hasSum_of_succ_pow {a : ℕ → ℂ} {C : ℝ} (k : ℕ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ k) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ a n * z ^ n) (∑' n : ℕ, a n * z ^ n) := by
  have hfps := hasFPowerSeriesOnBall_of_radius_ge_one (ofScalars_radius_ge_one_of_succ_pow k ha)
  have hz_eb : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hz
  simpa [mul_comm] using hfps.hasSum hz_eb

private lemma hasDerivAt_of_succ_pow {a : ℕ → ℂ} {C : ℝ} (k : ℕ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ k) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n)
      (∑' n : ℕ, ((n : ℂ) + 1) * a (n + 1) * z ^ n) z := by
  have hfps := hasFPowerSeriesOnBall_of_radius_ge_one (ofScalars_radius_ge_one_of_succ_pow k ha)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz_eb : ‖z‖ₑ < 1 := by rw [eNorm_eq_nnNorm]; exact_mod_cast hz
  have hana : AnalyticAt ℂ (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n) z :=
    hfps.analyticAt_of_mem (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz_ball)
  have hiter := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := z) hz_eb 1
  rw [iteratedDeriv_one] at hiter
  have hsumm : Summable fun m : ℕ ↦ (m.descFactorial 1 : ℂ) * a m * z ^ (m - 1) := by
    rw [← summable_nat_add_iff 1]
    have hs := (summable_succ_pow_mul_norm (norm_nonneg z) hz (k + 1)).mul_left (C * 2 ^ (k + 1))
    refine Summable.of_norm_bounded hs fun n ↦ ?_
    rw [Nat.descFactorial_one, Nat.add_sub_cancel, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast]
    have h2 : ((n : ℝ) + 1 + 1) ≤ 2 * ((n : ℝ) + 1) := by linarith
    have hk2 : ((n : ℝ) + 1 + 1) ^ (k + 1) ≤ 2 ^ (k + 1) * ((n : ℝ) + 1) ^ (k + 1) := by
      calc ((n : ℝ) + 1 + 1) ^ (k + 1)
          ≤ (2 * ((n : ℝ) + 1)) ^ (k + 1) := by gcongr
        _ = 2 ^ (k + 1) * ((n : ℝ) + 1) ^ (k + 1) := mul_pow _ _ _
    have ha1 : ‖a (n + 1)‖ ≤ C * ((n : ℝ) + 1 + 1) ^ k := by
      simpa [Nat.cast_add, Nat.cast_one] using ha (n + 1)
    have hC : 0 ≤ C := by simpa using (norm_nonneg (a 0)).trans (ha 0)
    calc ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * ‖z‖ ^ n
        ≤ ((n : ℝ) + 1 + 1) * (C * ((n : ℝ) + 1 + 1) ^ k) * ‖z‖ ^ n := by
          push_cast; gcongr; linarith
      _ = C * ((n : ℝ) + 1 + 1) ^ (k + 1) * ‖z‖ ^ n := by rw [pow_succ]; ring
      _ ≤ C * (2 ^ (k + 1) * ((n : ℝ) + 1) ^ (k + 1)) * ‖z‖ ^ n := by gcongr
      _ = C * 2 ^ (k + 1) * (((n : ℝ) + 1) ^ (k + 1) * ‖z‖ ^ n) := by ring
  have hderiv : deriv (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n) z =
      ∑' n : ℕ, ((n : ℂ) + 1) * a (n + 1) * z ^ n := by
    rw [hiter, hsumm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.descFactorial_one,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← hderiv]
  exact hana.differentiableAt.hasDerivAt

private lemma hasSum_shift_mul {g : ℕ → ℂ} {z S : ℂ} (hg : HasSum (fun n : ℕ ↦ g n * z ^ n) S) :
    HasSum (fun n : ℕ ↦ (match n with | 0 => 0 | m + 1 => g m) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, zero_mul, sub_zero]
  refine (hg.mul_left z).congr_fun fun n ↦ ?_
  rw [pow_succ']
  ring

private lemma im_tsum_of_real {c : ℕ → ℝ} {m : ℝ}
    (hs : Summable fun n : ℕ ↦ (c n : ℂ) * (m : ℂ) ^ n) :
    (∑' n : ℕ, (c n : ℂ) * (m : ℂ) ^ n).im = 0 := by
  have h0 : (fun n : ℕ ↦ (c n : ℂ) * (m : ℂ) ^ n) =
      fun n : ℕ ↦ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (c n * m ^ n) := by
    ext n; simp [Complex.ofRealCLM_apply]
  have hsum_r : Summable fun n : ℕ ↦ c n * m ^ n := by
    refine (Complex.reCLM.summable hs).congr fun n ↦ ?_
    norm_cast
  rw [h0, ← Complex.ofRealCLM.map_tsum hsum_r, Complex.ofRealCLM_apply, Complex.ofReal_im]

private lemma norm_coeffC_le (n : ℕ) :
    ‖(logExpansionCoeffC n : ℂ)‖ ≤ 1 * ((n : ℝ) + 1) ^ 0 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (logExpansionCoeffC_pos n).le, pow_zero, mul_one]
  exact logExpansionCoeffC_le_one n

private lemma norm_coeffD_le (n : ℕ) :
    ‖(logExpansionCoeffD n : ℂ)‖ ≤ (2 * Real.log 4 + 2) * ((n : ℝ) + 1) ^ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, pow_one]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hd := abs_logExpansionCoeffD_le n
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-! ### 3. The Four Power-Series Functions `P_K`, `Q_K`, `P_E`, `Q_E` -/

/-- Logarithmic-part power series $P_K(z) = -\frac{1}{2}\sum_{n=0}^{\infty} c_n z^n$ for
$K(\sqrt{1 - m})$. -/
def ellipticKSeriesP (z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n

/-- Analytic-part power series $Q_K(z) = -\frac{1}{2}\sum_{n=0}^{\infty} d_n z^n$ for
$K(\sqrt{1 - m})$. -/
def ellipticKSeriesQ (z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∑' n : ℕ, (logExpansionCoeffD n : ℂ) * z ^ n

/-- Logarithmic-part coefficient function $P_E(z) = z(P_K(z) - 2(1 - z)P_K'(z))$ for
$E(\sqrt{1 - m})$. -/
def ellipticESeriesP (z : ℂ) : ℂ :=
  z * (ellipticKSeriesP z - 2 * (1 - z) * deriv ellipticKSeriesP z)

/-- Analytic-part coefficient function
$Q_E(z) = z(Q_K(z) - 2(1 - z)Q_K'(z)) - 2(1 - z)P_K(z)$ for $E(\sqrt{1 - m})$. -/
def ellipticESeriesQ (z : ℂ) : ℂ :=
  z * (ellipticKSeriesQ z - 2 * (1 - z) * deriv ellipticKSeriesQ z) -
    2 * (1 - z) * ellipticKSeriesP z

/-- Definitional unfolding of `PaperLib.EllipticIntegral.ellipticKSeriesP`. -/
theorem ellipticKSeriesP_def (z : ℂ) :
    ellipticKSeriesP z = -(1 / 2 : ℂ) * ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n := by rfl

/-- Definitional unfolding of `PaperLib.EllipticIntegral.ellipticKSeriesQ`. -/
theorem ellipticKSeriesQ_def (z : ℂ) :
    ellipticKSeriesQ z = -(1 / 2 : ℂ) * ∑' n : ℕ, (logExpansionCoeffD n : ℂ) * z ^ n := by rfl

/-- Definitional unfolding of `PaperLib.EllipticIntegral.ellipticESeriesP`. -/
theorem ellipticESeriesP_def (z : ℂ) :
    ellipticESeriesP z = z * (ellipticKSeriesP z - 2 * (1 - z) * deriv ellipticKSeriesP z) := by rfl

/-- Definitional unfolding of `PaperLib.EllipticIntegral.ellipticESeriesQ`. -/
theorem ellipticESeriesQ_def (z : ℂ) :
    ellipticESeriesQ z =
      z * (ellipticKSeriesQ z - 2 * (1 - z) * deriv ellipticKSeriesQ z) -
        2 * (1 - z) * ellipticKSeriesP z := by rfl

/-- Value at zero: $P_K(0) = -1/2$. -/
@[simp] theorem ellipticKSeriesP_zero : ellipticKSeriesP 0 = -(1 / 2 : ℂ) := by
  rw [ellipticKSeriesP_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Value at zero: $Q_K(0) = \log 4$. -/
@[simp] theorem ellipticKSeriesQ_zero : ellipticKSeriesQ 0 = (Real.log 4 : ℂ) := by
  rw [ellipticKSeriesQ_def, tsum_eq_single 0]
  · simp [logExpansionCoeffD_zero]
  · intro n hn; simp [zero_pow hn]

/-- Value at zero: $P_E(0) = 0$. -/
@[simp] theorem ellipticESeriesP_zero : ellipticESeriesP 0 = 0 := by simp [ellipticESeriesP_def]

/-- Value at zero: $Q_E(0) = 1$. -/
@[simp] theorem ellipticESeriesQ_zero : ellipticESeriesQ 0 = 1 := by simp [ellipticESeriesQ_def]

/-- On the open unit disk `‖z‖ < 1`, $P_K(z) = -\frac{1}{2}\,{}_2F_1(1/2, 1/2; 1; z)$. -/
theorem ellipticKSeriesP_eq_ordinaryHypergeometric {z : ℂ} (hz : ‖z‖ < 1) :
    ellipticKSeriesP z = -(1 / 2 : ℂ) * ₂F₁ (1 / 2 : ℂ) (1 / 2) 1 z := by
  rw [ellipticKSeriesP_def]
  congr 1
  have hsum := hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 hz
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [ofReal_logExpansionCoeffC_eq_ordinaryHypergeometricCoefficient]

/-- Power-series expansion of `ellipticKSeriesP` on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_ellipticKSeriesP :
    HasFPowerSeriesOnBall ellipticKSeriesP
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        -(1 / 2 : ℂ) * (logExpansionCoeffC n : ℂ)) 0 1 := by
  have h := hasFPowerSeriesOnBall_of_radius_ge_one (ofScalars_radius_ge_one_of_succ_pow
    (a := fun n ↦ -(1 / 2 : ℂ) * (logExpansionCoeffC n : ℂ)) (C := 1) 0 fun n ↦ by
    rw [norm_mul]
    have hhalf : ‖-(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hc := norm_coeffC_le n
    nlinarith [norm_nonneg (logExpansionCoeffC n : ℂ)])
  have hfun : (fun z : ℂ ↦ ∑' n : ℕ, (-(1 / 2 : ℂ) * (logExpansionCoeffC n : ℂ)) * z ^ n) =
      ellipticKSeriesP := by
    ext z; rw [ellipticKSeriesP_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rwa [hfun] at h

/-- Power-series expansion of `ellipticKSeriesQ` on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_ellipticKSeriesQ :
    HasFPowerSeriesOnBall ellipticKSeriesQ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        -(1 / 2 : ℂ) * (logExpansionCoeffD n : ℂ)) 0 1 := by
  have h := hasFPowerSeriesOnBall_of_radius_ge_one (ofScalars_radius_ge_one_of_succ_pow
    (a := fun n ↦ -(1 / 2 : ℂ) * (logExpansionCoeffD n : ℂ)) (C := 2 * Real.log 4 + 2) 1
    fun n ↦ by
    rw [norm_mul]
    have hhalf : ‖-(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hd := norm_coeffD_le n
    nlinarith [norm_nonneg (logExpansionCoeffD n : ℂ)])
  have hfun : (fun z : ℂ ↦ ∑' n : ℕ, (-(1 / 2 : ℂ) * (logExpansionCoeffD n : ℂ)) * z ^ n) =
      ellipticKSeriesQ := by
    ext z; rw [ellipticKSeriesQ_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rwa [hfun] at h

/-- Complex analyticity of `ellipticKSeriesP` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_ellipticKSeriesP : AnalyticOnNhd ℂ ellipticKSeriesP (Metric.ball 0 1) :=
  fun _ hz ↦ hasFPowerSeriesOnBall_ellipticKSeriesP.analyticAt_of_mem
    (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz)

/-- Complex analyticity of `ellipticKSeriesQ` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_ellipticKSeriesQ : AnalyticOnNhd ℂ ellipticKSeriesQ (Metric.ball 0 1) :=
  fun _ hz ↦ hasFPowerSeriesOnBall_ellipticKSeriesQ.analyticAt_of_mem
    (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz)

/-- Complex analyticity of `ellipticESeriesP` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_ellipticESeriesP : AnalyticOnNhd ℂ ellipticESeriesP (Metric.ball 0 1) :=
  analyticOnNhd_id.mul (analyticOnNhd_ellipticKSeriesP.sub
    (((analyticOnNhd_const (v := (2 : ℂ))).mul
      (analyticOnNhd_const.sub analyticOnNhd_id)).mul analyticOnNhd_ellipticKSeriesP.deriv))

/-- Complex analyticity of `ellipticESeriesQ` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_ellipticESeriesQ : AnalyticOnNhd ℂ ellipticESeriesQ (Metric.ball 0 1) :=
  (analyticOnNhd_id.mul (analyticOnNhd_ellipticKSeriesQ.sub
    (((analyticOnNhd_const (v := (2 : ℂ))).mul
      (analyticOnNhd_const.sub analyticOnNhd_id)).mul analyticOnNhd_ellipticKSeriesQ.deriv))).sub
    (((analyticOnNhd_const (v := (2 : ℂ))).mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul
      analyticOnNhd_ellipticKSeriesP)

/-! ### 4. Termwise Derivatives, `E`-Series Coefficients, Real-Valuedness, and Real Analyticity -/

/-- Termwise derivative of `ellipticKSeriesP` on `‖z‖ < 1`. -/
theorem hasDerivAt_ellipticKSeriesP {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt ellipticKSeriesP
      (-(1 / 2 : ℂ) * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) z := by
  have h := hasDerivAt_of_succ_pow (a := fun n ↦ -(1 / 2 : ℂ) * (logExpansionCoeffC n : ℂ))
    (C := 1) 0 (fun n ↦ by
    rw [norm_mul]
    have hhalf : ‖-(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hc := norm_coeffC_le n
    nlinarith [norm_nonneg (logExpansionCoeffC n : ℂ)]) hz
  have hfun : (fun w : ℂ ↦ ∑' n : ℕ, (-(1 / 2 : ℂ) * (logExpansionCoeffC n : ℂ)) * w ^ n) =
      ellipticKSeriesP := by
    ext w; rw [ellipticKSeriesP_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rw [hfun] at h
  refine h.congr_deriv ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- Termwise derivative of `ellipticKSeriesQ` on `‖z‖ < 1`. -/
theorem hasDerivAt_ellipticKSeriesQ {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt ellipticKSeriesQ
      (-(1 / 2 : ℂ) * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n) z := by
  have h := hasDerivAt_of_succ_pow (a := fun n ↦ -(1 / 2 : ℂ) * (logExpansionCoeffD n : ℂ))
    (C := 2 * Real.log 4 + 2) 1 (fun n ↦ by
    rw [norm_mul]
    have hhalf : ‖-(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have hd := norm_coeffD_le n
    nlinarith [norm_nonneg (logExpansionCoeffD n : ℂ)]) hz
  have hfun : (fun w : ℂ ↦ ∑' n : ℕ, (-(1 / 2 : ℂ) * (logExpansionCoeffD n : ℂ)) * w ^ n) =
      ellipticKSeriesQ := by
    ext w; rw [ellipticKSeriesQ_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
  rw [hfun] at h
  refine h.congr_deriv ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- Power-series coefficient of $P_E(z)$ at degree $n$. -/
def ellipticESeriesPCoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    -(1 / 2 : ℝ) *
      ((2 * (n : ℝ) + 1) * logExpansionCoeffC n -
        2 * ((n : ℝ) + 1) * logExpansionCoeffC (n + 1))

/-- Base case `ellipticESeriesPCoeff 0 = 0`. -/
@[simp, grind =] theorem ellipticESeriesPCoeff_zero : ellipticESeriesPCoeff 0 = 0 := by rfl

/-- Step case of `ellipticESeriesPCoeff`. -/
@[simp, grind =] theorem ellipticESeriesPCoeff_succ (n : ℕ) :
    ellipticESeriesPCoeff (n + 1) =
      -(1 / 2 : ℝ) *
        ((2 * (n : ℝ) + 1) * logExpansionCoeffC n -
          2 * ((n : ℝ) + 1) * logExpansionCoeffC (n + 1)) := by rfl

/-- Power-series coefficient of $Q_E(z)$ at degree $n$. -/
def ellipticESeriesQCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    -(1 / 2 : ℝ) *
      ((2 * (n : ℝ) + 1) * logExpansionCoeffD n -
        2 * ((n : ℝ) + 1) * logExpansionCoeffD (n + 1) -
        2 * logExpansionCoeffC (n + 1) + 2 * logExpansionCoeffC n)

/-- Base case `ellipticESeriesQCoeff 0 = 1`. -/
@[simp, grind =] theorem ellipticESeriesQCoeff_zero : ellipticESeriesQCoeff 0 = 1 := by rfl

/-- Step case of `ellipticESeriesQCoeff`. -/
@[simp, grind =] theorem ellipticESeriesQCoeff_succ (n : ℕ) :
    ellipticESeriesQCoeff (n + 1) =
      -(1 / 2 : ℝ) *
        ((2 * (n : ℝ) + 1) * logExpansionCoeffD n -
          2 * ((n : ℝ) + 1) * logExpansionCoeffD (n + 1) -
          2 * logExpansionCoeffC (n + 1) + 2 * logExpansionCoeffC n) := by rfl

private lemma abs_ellipticESeriesPCoeff_le (n : ℕ) :
    |ellipticESeriesPCoeff n| ≤ 2 * ((n : ℝ) + 1) ^ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ellipticESeriesPCoeff_succ, Nat.cast_succ, abs_mul, pow_one]
    have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have hc1 := (abs_of_pos (logExpansionCoeffC_pos n)).symm ▸ logExpansionCoeffC_le_one n
    have hc2 := (abs_of_pos (logExpansionCoeffC_pos (n + 1))).symm ▸
      logExpansionCoeffC_le_one (n + 1)
    have htri := (abs_sub ((2 * (n : ℝ) + 1) * logExpansionCoeffC n)
      (2 * ((n : ℝ) + 1) * logExpansionCoeffC (n + 1)))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 1),
      abs_of_nonneg (by positivity : 0 ≤ 2 * ((n : ℝ) + 1))] at htri
    rw [hhalf]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma abs_ellipticESeriesQCoeff_le (n : ℕ) :
    |ellipticESeriesQCoeff n| ≤ (8 + 8 * Real.log 4) * ((n : ℝ) + 1) ^ 2 := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  cases n with
  | zero => simp; linarith
  | succ n =>
    rw [ellipticESeriesQCoeff_succ, Nat.cast_succ, abs_mul]
    have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have hd1 : |logExpansionCoeffD n| ≤ (2 * Real.log 4 + 2) * ((n : ℝ) + 1) := by
      have := abs_logExpansionCoeffD_le n; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hd2 : |logExpansionCoeffD (n + 1)| ≤ (2 * Real.log 4 + 2) * ((n : ℝ) + 2) := by
      have := abs_logExpansionCoeffD_le (n + 1); push_cast at this; nlinarith
    have hc1 := (abs_of_pos (logExpansionCoeffC_pos n)).symm ▸ logExpansionCoeffC_le_one n
    have hc2 := (abs_of_pos (logExpansionCoeffC_pos (n + 1))).symm ▸
      logExpansionCoeffC_le_one (n + 1)
    have h1 := abs_add_le ((2 * (n : ℝ) + 1) * logExpansionCoeffD n -
      2 * ((n : ℝ) + 1) * logExpansionCoeffD (n + 1) - 2 * logExpansionCoeffC (n + 1))
      (2 * logExpansionCoeffC n)
    have h2 := abs_sub ((2 * (n : ℝ) + 1) * logExpansionCoeffD n -
      2 * ((n : ℝ) + 1) * logExpansionCoeffD (n + 1)) (2 * logExpansionCoeffC (n + 1))
    have h3 := abs_sub ((2 * (n : ℝ) + 1) * logExpansionCoeffD n)
      (2 * ((n : ℝ) + 1) * logExpansionCoeffD (n + 1))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1 h2
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) + 1),
      abs_of_nonneg (by positivity : 0 ≤ 2 * ((n : ℝ) + 1))] at h3
    have hb1 : (2 * (n : ℝ) + 1) * |logExpansionCoeffD n| ≤
        (2 * ((n : ℝ) + 2)) * ((2 * Real.log 4 + 2) * ((n : ℝ) + 2)) := by
      gcongr
      · linarith
      · linarith
    have hb2 : 2 * ((n : ℝ) + 1) * |logExpansionCoeffD (n + 1)| ≤
        (2 * ((n : ℝ) + 2)) * ((2 * Real.log 4 + 2) * ((n : ℝ) + 2)) := by
      gcongr; linarith
    have hone : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc (1 : ℝ) ≤ 4 := by norm_num
        _ ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    have hmul_sum : (2 * ((n : ℝ) + 2)) * ((2 * Real.log 4 + 2) * ((n : ℝ) + 2)) =
        (4 * Real.log 4 + 4) * ((n : ℝ) + 2) ^ 2 := by ring
    have hr1 : ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 1 + 1) ^ 2 := by ring
    rw [hhalf]
    calc (1 / 2 : ℝ) * |(2 * (n : ℝ) + 1) * logExpansionCoeffD n -
          2 * ((n : ℝ) + 1) * logExpansionCoeffD (n + 1) -
          2 * logExpansionCoeffC (n + 1) + 2 * logExpansionCoeffC n|
        ≤ (1 / 2 : ℝ) * ((2 * (n : ℝ) + 1) * |logExpansionCoeffD n| +
            2 * ((n : ℝ) + 1) * |logExpansionCoeffD (n + 1)| +
            2 * |logExpansionCoeffC (n + 1)| + 2 * |logExpansionCoeffC n|) := by linarith
      _ ≤ (1 / 2 : ℝ) * ((4 * Real.log 4 + 4) * ((n : ℝ) + 2) ^ 2 +
            (4 * Real.log 4 + 4) * ((n : ℝ) + 2) ^ 2 + 2 * 1 + 2 * 1) := by linarith
      _ ≤ (1 / 2 : ℝ) * ((8 * Real.log 4 + 8) * ((n : ℝ) + 2) ^ 2 + 4 * ((n : ℝ) + 2) ^ 2) := by
          linarith
      _ = (6 + 4 * Real.log 4) * ((n : ℝ) + 2) ^ 2 := by ring
      _ ≤ (8 + 8 * Real.log 4) * ((n : ℝ) + 2) ^ 2 := by
          gcongr
          · norm_num
          · linarith
      _ = (8 + 8 * Real.log 4) * ((n : ℝ) + 1 + 1) ^ 2 := by rw [hr1]

private lemma norm_coeffC_deriv_le (n : ℕ) :
    ‖((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ)‖ ≤ 1 * ((n : ℝ) + 1) ^ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (logExpansionCoeffC_pos _).le, pow_one,
    one_mul]
  have hn : ‖(n : ℂ) + 1‖ ≤ (n : ℝ) + 1 := by
    simpa [Complex.norm_natCast] using norm_add_le (n : ℂ) 1
  have hc := logExpansionCoeffC_le_one (n + 1)
  nlinarith [norm_nonneg ((n : ℂ) + 1)]

private lemma norm_coeffD_deriv_le (n : ℕ) :
    ‖((n : ℂ) + 1) * (logExpansionCoeffD (n + 1) : ℂ)‖ ≤
      (4 * Real.log 4 + 4) * ((n : ℝ) + 1) ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hn : ‖(n : ℂ) + 1‖ ≤ (n : ℝ) + 1 := by
    simpa [Complex.norm_natCast] using norm_add_le (n : ℂ) 1
  have hd : |logExpansionCoeffD (n + 1)| ≤ (4 * Real.log 4 + 4) * ((n : ℝ) + 1) := by
    have h0 := abs_logExpansionCoeffD_le (n + 1)
    push_cast at h0
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := mul_le_mul hn hd (abs_nonneg _) (by positivity)
  linarith [show ((n : ℝ) + 1) * ((4 * Real.log 4 + 4) * ((n : ℝ) + 1)) =
    (4 * Real.log 4 + 4) * ((n : ℝ) + 1) ^ 2 by ring]

/-- Series formula for `ellipticESeriesP` on the open unit disk `‖z‖ < 1`. -/
theorem ellipticESeriesP_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    ellipticESeriesP z = ∑' n : ℕ, (ellipticESeriesPCoeff n : ℂ) * z ^ n := by
  have hd := hasDerivAt_ellipticKSeriesP hz
  have hsP := hasSum_of_succ_pow 0 norm_coeffC_le hz
  have hsP' := hasSum_of_succ_pow 1 norm_coeffC_deriv_le hz
  have hs1 := hasSum_shift_mul hsP
  have hs2 := hasSum_shift_mul hsP'
  have hs3 := hasSum_shift_mul hs2
  have hcomb := (hs1.sub (hs2.mul_left 2)).add (hs3.mul_left 2)
  have hrhs : ellipticESeriesP z =
      -(1 / 2 : ℂ) * (z * (∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n) -
        2 * (z * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) +
        2 * (z * (z * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n))) := by
    rw [ellipticESeriesP_def, hd.deriv, ellipticKSeriesP_def]
    ring
  rw [hrhs]
  refine (hcomb.mul_left (-(1 / 2 : ℂ))).unique ?_
  have hmain : HasSum (fun n : ℕ ↦ (ellipticESeriesPCoeff n : ℂ) * z ^ n)
      (∑' n : ℕ, (ellipticESeriesPCoeff n : ℂ) * z ^ n) :=
    hasSum_of_succ_pow (a := fun n ↦ (ellipticESeriesPCoeff n : ℂ)) (C := 2) 1 (fun n ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_ellipticESeriesPCoeff_le n) hz
  refine hmain.congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [ellipticESeriesPCoeff_succ]; ring
    | succ k =>
      simp only [ellipticESeriesPCoeff_succ, Nat.cast_succ, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub,
        Complex.ofReal_add]
      push_cast; ring

/-- Power-series expansion of `ellipticESeriesP` on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_ellipticESeriesP :
    HasFPowerSeriesOnBall ellipticESeriesP
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (ellipticESeriesPCoeff n : ℂ)) 0 1 := by
  have hrad := ofScalars_radius_ge_one_of_succ_pow
    (a := fun n ↦ (ellipticESeriesPCoeff n : ℂ)) (C := 2) 1 fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_ellipticESeriesPCoeff_le n
  refine (hasFPowerSeriesOnBall_of_radius_ge_one hrad).congr fun {z} hz ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hz
  exact (ellipticESeriesP_eq_tsum (by exact_mod_cast hz)).symm

/-- Series formula for `ellipticESeriesQ` on the open unit disk `‖z‖ < 1`. -/
theorem ellipticESeriesQ_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    ellipticESeriesQ z = ∑' n : ℕ, (ellipticESeriesQCoeff n : ℂ) * z ^ n := by
  have hdQ := hasDerivAt_ellipticKSeriesQ hz
  have hsP := hasSum_of_succ_pow 0 norm_coeffC_le hz
  have hs1 := hasSum_shift_mul (hasSum_of_succ_pow 1 norm_coeffD_le hz)
  have hs2 := hasSum_shift_mul (hasSum_of_succ_pow 2 norm_coeffD_deriv_le hz)
  have hs3 := hasSum_shift_mul hs2
  have hs4 := hasSum_shift_mul hsP
  have hcomb := (((hs1.sub (hs2.mul_left 2)).add (hs3.mul_left 2)).sub (hsP.mul_left 2)).add
    (hs4.mul_left 2)
  have hrhs : ellipticESeriesQ z =
      -(1 / 2 : ℂ) * (z * (∑' n : ℕ, (logExpansionCoeffD n : ℂ) * z ^ n) -
        2 * (z * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n) +
        2 * (z * (z * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n)) -
        2 * (∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n) +
        2 * (z * ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n)) := by
    rw [ellipticESeriesQ_def, hdQ.deriv, ellipticKSeriesQ_def, ellipticKSeriesP_def]
    ring
  rw [hrhs]
  refine (hcomb.mul_left (-(1 / 2 : ℂ))).unique ?_
  have hmain : HasSum (fun n : ℕ ↦ (ellipticESeriesQCoeff n : ℂ) * z ^ n)
      (∑' n : ℕ, (ellipticESeriesQCoeff n : ℂ) * z ^ n) :=
    hasSum_of_succ_pow (a := fun n ↦ (ellipticESeriesQCoeff n : ℂ)) (C := 8 + 8 * Real.log 4) 2
      (fun n ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_ellipticESeriesQCoeff_le n) hz
  refine hmain.congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [ellipticESeriesQCoeff_succ]; ring
    | succ k =>
      simp only [ellipticESeriesQCoeff_succ, Nat.cast_succ, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub,
        Complex.ofReal_add]
      push_cast; ring

/-- Power-series expansion of `ellipticESeriesQ` on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_ellipticESeriesQ :
    HasFPowerSeriesOnBall ellipticESeriesQ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (ellipticESeriesQCoeff n : ℂ)) 0 1 := by
  have hrad := ofScalars_radius_ge_one_of_succ_pow
    (a := fun n ↦ (ellipticESeriesQCoeff n : ℂ)) (C := 8 + 8 * Real.log 4) 2 fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_ellipticESeriesQCoeff_le n
  refine (hasFPowerSeriesOnBall_of_radius_ge_one hrad).congr fun {z} hz ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hz
  exact (ellipticESeriesQ_eq_tsum (by exact_mod_cast hz)).symm

private lemma norm_ofReal_lt_one_of_mem {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) : ‖(m : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_lt] using hm

/-- For real $m \in (-1, 1)$, $P_K(m)$ is real-valued. -/
theorem ellipticKSeriesP_im_eq_zero {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    (ellipticKSeriesP (m : ℂ)).im = 0 := by
  rw [ellipticKSeriesP_def]
  have him := im_tsum_of_real
    (hasSum_of_succ_pow 0 norm_coeffC_le (norm_ofReal_lt_one_of_mem hm)).summable
  simp only [Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
    neg_zero, zero_mul, him, mul_zero, add_zero]

/-- For real $m \in (-1, 1)$, $Q_K(m)$ is real-valued. -/
theorem ellipticKSeriesQ_im_eq_zero {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    (ellipticKSeriesQ (m : ℂ)).im = 0 := by
  rw [ellipticKSeriesQ_def]
  have him := im_tsum_of_real
    (hasSum_of_succ_pow 1 norm_coeffD_le (norm_ofReal_lt_one_of_mem hm)).summable
  simp only [Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
    neg_zero, zero_mul, him, mul_zero, add_zero]

/-- For real $m \in (-1, 1)$, $P_E(m)$ is real-valued. -/
theorem ellipticESeriesP_im_eq_zero {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    (ellipticESeriesP (m : ℂ)).im = 0 := by
  have hm_abs := norm_ofReal_lt_one_of_mem hm
  have hs := (hasSum_of_succ_pow (a := fun n ↦ (ellipticESeriesPCoeff n : ℂ)) (C := 2) 1
    (fun n ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_ellipticESeriesPCoeff_le n)
    hm_abs).summable
  rw [ellipticESeriesP_eq_tsum hm_abs]
  exact im_tsum_of_real hs

/-- For real $m \in (-1, 1)$, $Q_E(m)$ is real-valued. -/
theorem ellipticESeriesQ_im_eq_zero {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    (ellipticESeriesQ (m : ℂ)).im = 0 := by
  have hm_abs := norm_ofReal_lt_one_of_mem hm
  have hs := (hasSum_of_succ_pow (a := fun n ↦ (ellipticESeriesQCoeff n : ℂ))
    (C := 8 + 8 * Real.log 4) 2
    (fun n ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_ellipticESeriesQCoeff_le n)
    hm_abs).summable
  rw [ellipticESeriesQ_eq_tsum hm_abs]
  exact im_tsum_of_real hs

private lemma analyticOnNhd_real_re_of_complex {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℝ (fun m : ℝ ↦ (f (m : ℂ)).re) (Ioo (-1) 1) := by
  intro m hm
  have hm_ball : (m : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using norm_ofReal_lt_one_of_mem hm
  have h1 : AnalyticAt ℝ (f ∘ (Complex.ofRealCLM : ℝ → ℂ)) m :=
    (hf (m : ℂ) hm_ball).restrictScalars.comp (Complex.ofRealCLM.analyticAt m)
  have h2 : AnalyticAt ℝ ((Complex.reCLM : ℂ → ℝ) ∘ (f ∘ (Complex.ofRealCLM : ℝ → ℂ))) m :=
    (Complex.reCLM.analyticAt _).comp h1
  simpa [Function.comp_def, Complex.reCLM_apply, Complex.ofRealCLM_apply] using h2

/-- Real analyticity of $m \mapsto \mathrm{Re}\,P_K(m)$ on $(-1, 1)$. -/
theorem analyticOnNhd_ellipticKSeriesP_re :
    AnalyticOnNhd ℝ (fun m : ℝ ↦ (ellipticKSeriesP (m : ℂ)).re) (Ioo (-1) 1) :=
  analyticOnNhd_real_re_of_complex analyticOnNhd_ellipticKSeriesP

/-- Real analyticity of $m \mapsto \mathrm{Re}\,Q_K(m)$ on $(-1, 1)$. -/
theorem analyticOnNhd_ellipticKSeriesQ_re :
    AnalyticOnNhd ℝ (fun m : ℝ ↦ (ellipticKSeriesQ (m : ℂ)).re) (Ioo (-1) 1) :=
  analyticOnNhd_real_re_of_complex analyticOnNhd_ellipticKSeriesQ

/-- Real analyticity of $m \mapsto \mathrm{Re}\,P_E(m)$ on $(-1, 1)$. -/
theorem analyticOnNhd_ellipticESeriesP_re :
    AnalyticOnNhd ℝ (fun m : ℝ ↦ (ellipticESeriesP (m : ℂ)).re) (Ioo (-1) 1) :=
  analyticOnNhd_real_re_of_complex analyticOnNhd_ellipticESeriesP

/-- Real analyticity of $m \mapsto \mathrm{Re}\,Q_E(m)$ on $(-1, 1)$. -/
theorem analyticOnNhd_ellipticESeriesQ_re :
    AnalyticOnNhd ℝ (fun m : ℝ ↦ (ellipticESeriesQ (m : ℂ)).re) (Ioo (-1) 1) :=
  analyticOnNhd_real_re_of_complex analyticOnNhd_ellipticESeriesQ

/-! ### 5. Self-Adjoint Hypergeometric Differential Equations -/

private lemma norm_n_coeffC_le (n : ℕ) :
    ‖(n : ℂ) * (logExpansionCoeffC n : ℂ)‖ ≤ 1 * ((n : ℝ) + 1) ^ 1 := by
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (logExpansionCoeffC_pos n).le, pow_one, one_mul]
  have hc := logExpansionCoeffC_le_one n
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma norm_n1_sq_coeffC_le (n : ℕ) :
    ‖((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ)‖ ≤ 1 * ((n : ℝ) + 1) ^ 2 := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (logExpansionCoeffC_pos _).le,
    one_mul]
  have hn : ‖(n : ℂ) + 1‖ ≤ (n : ℝ) + 1 := by
    simpa [Complex.norm_natCast] using norm_add_le (n : ℂ) 1
  have hsq : ‖(n : ℂ) + 1‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by gcongr
  have hc := logExpansionCoeffC_le_one (n + 1)
  nlinarith [sq_nonneg ‖(n : ℂ) + 1‖]

private lemma norm_n_coeffD_le (n : ℕ) :
    ‖(n : ℂ) * (logExpansionCoeffD n : ℂ)‖ ≤ (2 * Real.log 4 + 2) * ((n : ℝ) + 1) ^ 2 := by
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hd : |logExpansionCoeffD n| ≤ (2 * Real.log 4 + 2) * ((n : ℝ) + 1) := by
    have := abs_logExpansionCoeffD_le n; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := mul_le_mul (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) hd (abs_nonneg _) (by positivity)
  linarith [show ((n : ℝ) + 1) * ((2 * Real.log 4 + 2) * ((n : ℝ) + 1)) =
    (2 * Real.log 4 + 2) * ((n : ℝ) + 1) ^ 2 by ring]

private lemma norm_n1_sq_coeffD_le (n : ℕ) :
    ‖((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ)‖ ≤
      (4 * Real.log 4 + 4) * ((n : ℝ) + 1) ^ 3 := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hn : ‖(n : ℂ) + 1‖ ≤ (n : ℝ) + 1 := by
    simpa [Complex.norm_natCast] using norm_add_le (n : ℂ) 1
  have hsq : ‖(n : ℂ) + 1‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by gcongr
  have hd : |logExpansionCoeffD (n + 1)| ≤ (4 * Real.log 4 + 4) * ((n : ℝ) + 1) := by
    have h0 := abs_logExpansionCoeffD_le (n + 1)
    push_cast at h0
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := mul_le_mul hsq hd (abs_nonneg _) (by positivity)
  linarith [show ((n : ℝ) + 1) ^ 2 * ((4 * Real.log 4 + 4) * ((n : ℝ) + 1)) =
    (4 * Real.log 4 + 4) * ((n : ℝ) + 1) ^ 3 by ring]

private lemma tsum_z_mul_derivC {z : ℂ} (hz : ‖z‖ < 1) :
    z * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n =
      ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffC n : ℂ) * z ^ n := by
  have h := hasSum_shift_mul (hasSum_of_succ_pow 1 norm_coeffC_deriv_le hz)
  rw [← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  cases n with | zero => simp | succ m => push_cast; ring

private lemma tsum_z_mul_derivD {z : ℂ} (hz : ‖z‖ < 1) :
    z * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n =
      ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffD n : ℂ) * z ^ n := by
  have h := hasSum_shift_mul (hasSum_of_succ_pow 2 norm_coeffD_deriv_le hz)
  rw [← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  cases n with | zero => simp | succ m => push_cast; ring

private lemma hasSum_n_sq_coeffC {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) ^ 2 * (logExpansionCoeffC n : ℂ) * z ^ n)
      (z * ∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) := by
  refine (hasSum_shift_mul (hasSum_of_succ_pow 2 norm_n1_sq_coeffC_le hz)).congr_fun fun n ↦ ?_
  cases n with | zero => simp | succ m => push_cast; ring

private lemma hasSum_n_sq_coeffD {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) ^ 2 * (logExpansionCoeffD n : ℂ) * z ^ n)
      (z * ∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n) := by
  refine (hasSum_shift_mul (hasSum_of_succ_pow 3 norm_n1_sq_coeffD_le hz)).congr_fun fun n ↦ ?_
  cases n with | zero => simp | succ m => push_cast; ring

/-- Complex self-adjoint hypergeometric ODE for `ellipticKSeriesP` on `‖z‖ < 1`:
$\frac{\mathrm{d}}{\mathrm{d}z}\bigl(z(1 - z) P_K'(z)\bigr) = \frac{1}{4} P_K(z)$. -/
theorem hasDerivAt_selfAdjoint_ellipticKSeriesP {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w * (1 - w) * deriv ellipticKSeriesP w)
      ((1 / 4 : ℂ) * ellipticKSeriesP z) z := by
  have heq : EqOn (fun w : ℂ ↦ w * (1 - w) * deriv ellipticKSeriesP w)
      (fun w : ℂ ↦ -(1 / 2 : ℂ) *
        ((1 - w) * ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffC n : ℂ) * w ^ n))
      (Metric.ball 0 1) := by
    intro w hw; dsimp only
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [(hasDerivAt_ellipticKSeriesP hw1).deriv, ← tsum_z_mul_derivC hw1]; ring
  have hT : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffC n : ℂ) * w ^ n)
      (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) z := by
    refine (hasDerivAt_of_succ_pow 1 norm_n_coeffC_le hz).congr_deriv (tsum_congr fun n ↦ ?_)
    push_cast; ring
  have hfull := ((((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).mul hT).const_mul
    (-(1 / 2 : ℂ))).congr_of_eventuallyEq (heq.eventuallyEq_of_mem
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz)))
  refine hfull.congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]
  have hcomb := ((hasSum_of_succ_pow 2 norm_n1_sq_coeffC_le hz).sub (hasSum_n_sq_coeffC hz)).sub
    (hasSum_of_succ_pow 1 norm_n_coeffC_le hz)
  rw [show (-(1 / 2 : ℂ)) * ((0 - 1) * ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffC n : ℂ) * z ^ n +
      (1 - z) * ∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) =
      -(1 / 2 : ℂ) * ((∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n -
        z * ∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) -
        ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffC n : ℂ) * z ^ n) by ring, ellipticKSeriesP_def]
  have htarget := (hasSum_of_succ_pow 0 norm_coeffC_le hz).mul_left (1 / 4 : ℂ)
  rw [show (1 / 4 : ℂ) * (-(1 / 2 : ℂ) * ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n) =
      -(1 / 2 : ℂ) * ((1 / 4 : ℂ) * ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n) by ring]
  congr 1
  refine hcomb.unique (htarget.congr_fun fun n ↦ ?_)
  have hrec := congrArg (Complex.ofReal : ℝ → ℂ) (logExpansionCoeffC_succ_mul n)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] at hrec
  calc ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n -
        (n : ℂ) ^ 2 * (logExpansionCoeffC n : ℂ) * z ^ n -
        (n : ℂ) * (logExpansionCoeffC n : ℂ) * z ^ n
      = (((n : ℂ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) : ℂ) -
          ((n : ℂ) ^ 2 + (n : ℂ)) * (logExpansionCoeffC n : ℂ)) * z ^ n := by ring
    _ = (((n : ℂ) + 1 / 2) ^ 2 * (logExpansionCoeffC n : ℂ) -
          ((n : ℂ) ^ 2 + (n : ℂ)) * (logExpansionCoeffC n : ℂ)) * z ^ n := by rw [hrec]
    _ = (1 / 4 : ℂ) * ((logExpansionCoeffC n : ℂ) * z ^ n) := by ring

/-- Complex inhomogeneous hypergeometric ODE for `ellipticKSeriesQ` on `‖z‖ < 1`:
$\frac{\mathrm{d}}{\mathrm{d}z}\bigl(z(1 - z) Q_K'(z)\bigr) = \frac{1}{4} Q_K(z) + P_K(z) -
2(1 - z) P_K'(z)$. -/
theorem hasDerivAt_selfAdjoint_ellipticKSeriesQ {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ w * (1 - w) * deriv ellipticKSeriesQ w)
      ((1 / 4 : ℂ) * ellipticKSeriesQ z + ellipticKSeriesP z -
        2 * (1 - z) * deriv ellipticKSeriesP z) z := by
  have heq : EqOn (fun w : ℂ ↦ w * (1 - w) * deriv ellipticKSeriesQ w)
      (fun w : ℂ ↦ -(1 / 2 : ℂ) *
        ((1 - w) * ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffD n : ℂ) * w ^ n))
      (Metric.ball 0 1) := by
    intro w hw; dsimp only
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [(hasDerivAt_ellipticKSeriesQ hw1).deriv, ← tsum_z_mul_derivD hw1]; ring
  have hT : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffD n : ℂ) * w ^ n)
      (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n) z := by
    refine (hasDerivAt_of_succ_pow 2 norm_n_coeffD_le hz).congr_deriv (tsum_congr fun n ↦ ?_)
    push_cast; ring
  have hfull := ((((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).mul hT).const_mul
    (-(1 / 2 : ℂ))).congr_of_eventuallyEq (heq.eventuallyEq_of_mem
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz)))
  refine hfull.congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]
  have hcombL := ((hasSum_of_succ_pow 3 norm_n1_sq_coeffD_le hz).sub (hasSum_n_sq_coeffD hz)).sub
    (hasSum_of_succ_pow 2 norm_n_coeffD_le hz)
  have hcombR := ((((hasSum_of_succ_pow 1 norm_coeffD_le hz).mul_left (1 / 4 : ℂ)).add
    (hasSum_of_succ_pow 0 norm_coeffC_le hz)).sub
    ((hasSum_of_succ_pow 1 norm_coeffC_deriv_le hz).mul_left 2)).add
    ((hasSum_of_succ_pow 1 norm_n_coeffC_le hz).mul_left 2)
  rw [show (-(1 / 2 : ℂ)) * ((0 - 1) * ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffD n : ℂ) * z ^ n +
      (1 - z) * ∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n) =
      -(1 / 2 : ℂ) * ((∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n -
        z * ∑' n : ℕ, ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n) -
        ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffD n : ℂ) * z ^ n) by ring]
  have hRHS : (1 / 4 : ℂ) * ellipticKSeriesQ z + ellipticKSeriesP z -
      2 * (1 - z) * deriv ellipticKSeriesP z =
      -(1 / 2 : ℂ) * ((1 / 4 : ℂ) * ∑' n : ℕ, (logExpansionCoeffD n : ℂ) * z ^ n +
        ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n -
        2 * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n +
        2 * ∑' n : ℕ, (n : ℂ) * (logExpansionCoeffC n : ℂ) * z ^ n) := by
    rw [(hasDerivAt_ellipticKSeriesP hz).deriv, ellipticKSeriesQ_def, ellipticKSeriesP_def]
    rw [show (1 / 4 : ℂ) * (-(1 / 2 : ℂ) * ∑' n : ℕ, (logExpansionCoeffD n : ℂ) * z ^ n) +
          -(1 / 2 : ℂ) * ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n -
          2 * (1 - z) * (-(1 / 2 : ℂ) *
            ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) =
        -(1 / 2 : ℂ) * ((1 / 4 : ℂ) * ∑' n : ℕ, (logExpansionCoeffD n : ℂ) * z ^ n +
          ∑' n : ℕ, (logExpansionCoeffC n : ℂ) * z ^ n -
          2 * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n +
          2 * (z * ∑' n : ℕ, ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n)) by ring,
      tsum_z_mul_derivC hz]
  rw [hRHS]
  congr 1
  refine hcombL.unique (hcombR.congr_fun fun n ↦ ?_)
  have hrec_c := logExpansionCoeffC_succ_mul n
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hid_real : ((n : ℝ) + 1) ^ 2 * logExpansionCoeffD (n + 1) -
      ((n : ℝ) ^ 2 + (n : ℝ)) * logExpansionCoeffD n =
      (1 / 4 : ℝ) * logExpansionCoeffD n + (2 * (n : ℝ) + 1) * logExpansionCoeffC n -
        2 * ((n : ℝ) + 1) * logExpansionCoeffC (n + 1) := by
    rw [logExpansionCoeffD_def, logExpansionCoeffD_def, logExpansionBeta_succ]
    have hsplit : ((n : ℝ) + 1) ^ 2 * (logExpansionCoeffC (n + 1) *
        (logExpansionBeta n + 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)))) -
        ((n : ℝ) ^ 2 + (n : ℝ)) * (logExpansionCoeffC n * logExpansionBeta n) =
        (((n : ℝ) + 1) ^ 2 * logExpansionCoeffC (n + 1) -
          ((n : ℝ) ^ 2 + (n : ℝ)) * logExpansionCoeffC n) * logExpansionBeta n +
          2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * logExpansionCoeffC (n + 1) := by
      field_simp [hn1, h2n1]; ring
    rw [hsplit, hrec_c]
    have hcross : 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * logExpansionCoeffC (n + 1) =
        (2 * (n : ℝ) + 1) * logExpansionCoeffC n -
          2 * ((n : ℝ) + 1) * logExpansionCoeffC (n + 1) := by
      have hc_eq : (2 * (n : ℝ) + 1) ^ 2 * logExpansionCoeffC n =
          4 * ((n : ℝ) + 1) ^ 2 * logExpansionCoeffC (n + 1) := by
        linear_combination -4 * hrec_c
      field_simp [h2n1]; linear_combination -hc_eq
    rw [hcross]; ring
  have hid := congrArg (Complex.ofReal : ℝ → ℂ) hid_real
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat] at hid
  calc ((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ) * z ^ n -
        (n : ℂ) ^ 2 * (logExpansionCoeffD n : ℂ) * z ^ n -
        (n : ℂ) * (logExpansionCoeffD n : ℂ) * z ^ n
      = (((n : ℂ) + 1) ^ 2 * (logExpansionCoeffD (n + 1) : ℂ) -
          ((n : ℂ) ^ 2 + (n : ℂ)) * (logExpansionCoeffD n : ℂ)) * z ^ n := by ring
    _ = ((1 / 4 : ℂ) * (logExpansionCoeffD n : ℂ) +
          (2 * (n : ℂ) + 1) * (logExpansionCoeffC n : ℂ) -
          2 * ((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ)) * z ^ n := by rw [hid]
    _ = (1 / 4 : ℂ) * ((logExpansionCoeffD n : ℂ) * z ^ n) +
          (logExpansionCoeffC n : ℂ) * z ^ n -
          2 * (((n : ℂ) + 1) * (logExpansionCoeffC (n + 1) : ℂ) * z ^ n) +
          2 * ((n : ℂ) * (logExpansionCoeffC n : ℂ) * z ^ n) := by ring

/-! ### 6. Logarithmic Expansions of `K(√(1 - m))` and `E(√(1 - m))` via Wronskian Uniqueness -/

private lemma mem_ball_of_mem_Ioo {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    (m : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [Metric.mem_ball, dist_zero_right] using norm_ofReal_lt_one_of_mem hm

private lemma hasDerivAt_ellipticKSeriesP_re {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (ellipticKSeriesP (x : ℂ)).re)
      (deriv ellipticKSeriesP (m : ℂ)).re m :=
  (analyticOnNhd_ellipticKSeriesP (m : ℂ)
    (mem_ball_of_mem_Ioo hm)).differentiableAt.hasDerivAt.real_of_complex

private lemma hasDerivAt_ellipticKSeriesQ_re {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (ellipticKSeriesQ (x : ℂ)).re)
      (deriv ellipticKSeriesQ (m : ℂ)).re m :=
  (analyticOnNhd_ellipticKSeriesQ (m : ℂ)
    (mem_ball_of_mem_Ioo hm)).differentiableAt.hasDerivAt.real_of_complex

private lemma hasDerivAt_selfAdjoint_ellipticKSeriesP_re {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ x * (1 - x) * (deriv ellipticKSeriesP (x : ℂ)).re)
      ((1 / 4 : ℝ) * (ellipticKSeriesP (m : ℂ)).re) m := by
  have h := (hasDerivAt_selfAdjoint_ellipticKSeriesP (norm_ofReal_lt_one_of_mem hm)).real_of_complex
  have hfun : (fun x : ℝ ↦ ((x : ℂ) * (1 - (x : ℂ)) * deriv ellipticKSeriesP (x : ℂ)).re) =
      fun x : ℝ ↦ x * (1 - x) * (deriv ellipticKSeriesP (x : ℂ)).re := by
    ext x
    rw [show (x : ℂ) * (1 - (x : ℂ)) = ((x * (1 - x) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [hfun] at h
  refine h.congr_deriv ?_
  rw [show (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

private lemma hasDerivAt_selfAdjoint_ellipticKSeriesQ_re {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ x * (1 - x) * (deriv ellipticKSeriesQ (x : ℂ)).re)
      ((1 / 4 : ℝ) * (ellipticKSeriesQ (m : ℂ)).re + (ellipticKSeriesP (m : ℂ)).re -
        2 * (1 - m) * (deriv ellipticKSeriesP (m : ℂ)).re) m := by
  have h := (hasDerivAt_selfAdjoint_ellipticKSeriesQ (norm_ofReal_lt_one_of_mem hm)).real_of_complex
  have hfun : (fun x : ℝ ↦ ((x : ℂ) * (1 - (x : ℂ)) * deriv ellipticKSeriesQ (x : ℂ)).re) =
      fun x : ℝ ↦ x * (1 - x) * (deriv ellipticKSeriesQ (x : ℂ)).re := by
    ext x
    rw [show (x : ℂ) * (1 - (x : ℂ)) = ((x * (1 - x) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [hfun] at h
  refine h.congr_deriv ?_
  rw [show (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    show 2 * (1 - (m : ℂ)) = (((2 * (1 - m) : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private noncomputable def logCandY (m : ℝ) : ℝ :=
  (ellipticKSeriesP (m : ℂ)).re * Real.log m + (ellipticKSeriesQ (m : ℂ)).re

private noncomputable def logCandYFlux (m : ℝ) : ℝ :=
  m * (1 - m) * (deriv ellipticKSeriesP (m : ℂ)).re * Real.log m +
    (1 - m) * (ellipticKSeriesP (m : ℂ)).re +
    m * (1 - m) * (deriv ellipticKSeriesQ (m : ℂ)).re

private lemma hasDerivAt_logCandY {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt logCandY (logCandYFlux m / (m * (1 - m))) m := by
  have hm_oo : m ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hm.1], hm.2⟩
  refine (((hasDerivAt_ellipticKSeriesP_re hm_oo).fun_mul
    (Real.hasDerivAt_log hm.1.ne')).fun_add
    (hasDerivAt_ellipticKSeriesQ_re hm_oo)).congr_deriv ?_
  have hm0 : m ≠ 0 := hm.1.ne'
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.2.ne'
  simp only [logCandYFlux]
  field_simp [hm0, hm1]

private lemma hasDerivAt_one_sub (m : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) m := by
  simpa using (hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id m)

private lemma hasDerivAt_logCandYFlux {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt logCandYFlux ((1 / 4 : ℝ) * logCandY m) m := by
  have hm_oo : m ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hm.1], hm.2⟩
  refine ((((hasDerivAt_selfAdjoint_ellipticKSeriesP_re hm_oo).fun_mul
    (Real.hasDerivAt_log hm.1.ne')).fun_add
    ((hasDerivAt_one_sub m).fun_mul (hasDerivAt_ellipticKSeriesP_re hm_oo))).fun_add
    (hasDerivAt_selfAdjoint_ellipticKSeriesQ_re hm_oo)).congr_deriv ?_
  have hm0 : m ≠ 0 := hm.1.ne'
  simp only [logCandY]; field_simp [hm0]; ring

private lemma hasDerivAt_legendreK_sqrt {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.Real.legendreK √x)
      ((TauCeti.Real.legendreEc √m - (1 - m) * TauCeti.Real.legendreK √m) /
        (2 * m * (1 - m))) m := by
  have hm_sq : (√m) ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  refine ((TauCeti.Real.hasDerivAt_legendreK hm_sq).comp m
    ((hasDerivAt_id m).sqrt hm.1.ne')).congr_deriv ?_
  have hm0 : m ≠ 0 := hm.1.ne'
  have hsq0 : √m ≠ 0 := (Real.sqrt_pos.mpr hm.1).ne'
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.2.ne'
  dsimp only [id_eq]; rw [Real.sq_sqrt hm.1.le]; field_simp [hm0, hsq0, hm1]
  rw [Real.sq_sqrt hm.1.le]; ring

private lemma hasDerivAt_legendreEc_sqrt {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.Real.legendreEc √x)
      ((TauCeti.Real.legendreEc √m - TauCeti.Real.legendreK √m) / (2 * m)) m := by
  have hm_sq : (√m) ^ 2 < 1 := by rw [Real.sq_sqrt hm.1.le]; exact hm.2
  refine ((TauCeti.Real.hasDerivAt_legendreEc hm_sq).comp m
    ((hasDerivAt_id m).sqrt hm.1.ne')).congr_deriv ?_
  have hm0 : m ≠ 0 := hm.1.ne'
  have hsq0 : √m ≠ 0 := (Real.sqrt_pos.mpr hm.1).ne'
  dsimp only [id_eq]; field_simp [hm0, hsq0]; rw [Real.sq_sqrt hm.1.le]

private lemma hasDerivAt_selfAdjoint_legendreK_sqrt {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (TauCeti.Real.legendreEc √x - (1 - x) * TauCeti.Real.legendreK √x))
      ((1 / 4 : ℝ) * TauCeti.Real.legendreK √m) m := by
  refine (((hasDerivAt_legendreEc_sqrt hm).fun_sub
    ((hasDerivAt_one_sub m).fun_mul (hasDerivAt_legendreK_sqrt hm))).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  have hm0 : m ≠ 0 := hm.1.ne'
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.2.ne'
  field_simp [hm0, hm1]; ring

private lemma hasDerivAt_legendreK_sqrt_one_sub {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.Real.legendreK √(1 - x))
      (-(TauCeti.Real.legendreEc √(1 - m) - m * TauCeti.Real.legendreK √(1 - m)) /
        (2 * m * (1 - m))) m := by
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm.2
  have hm_sq : (√(1 - m)) ^ 2 < 1 := by rw [Real.sq_sqrt h1m_pos.le]; linarith [hm.1]
  refine ((TauCeti.Real.hasDerivAt_legendreK hm_sq).comp m
    ((hasDerivAt_one_sub m).sqrt h1m_pos.ne')).congr_deriv ?_
  have hm0 : m ≠ 0 := hm.1.ne'
  have hsq0 : √(1 - m) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
  have hm1 : 1 - m ≠ 0 := h1m_pos.ne'
  rw [Real.sq_sqrt h1m_pos.le, sub_sub_cancel]; field_simp [hm0, hsq0, hm1]
  rw [Real.sq_sqrt h1m_pos.le]; ring

private lemma hasDerivAt_legendreEc_sqrt_one_sub {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.Real.legendreEc √(1 - x))
      (-(TauCeti.Real.legendreEc √(1 - m) - TauCeti.Real.legendreK √(1 - m)) /
        (2 * (1 - m))) m := by
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm.2
  have hm_sq : (√(1 - m)) ^ 2 < 1 := by rw [Real.sq_sqrt h1m_pos.le]; linarith [hm.1]
  refine ((TauCeti.Real.hasDerivAt_legendreEc hm_sq).comp m
    ((hasDerivAt_one_sub m).sqrt h1m_pos.ne')).congr_deriv ?_
  have hsq0 : √(1 - m) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
  have hm1 : 1 - m ≠ 0 := h1m_pos.ne'
  field_simp [hsq0, hm1]; rw [Real.sq_sqrt h1m_pos.le]; ring

private lemma hasDerivAt_selfAdjoint_legendreK_sqrt_one_sub {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ ↦
        -(1 / 2 : ℝ) * (TauCeti.Real.legendreEc √(1 - x) - x * TauCeti.Real.legendreK √(1 - x)))
      ((1 / 4 : ℝ) * TauCeti.Real.legendreK √(1 - m)) m := by
  refine (((hasDerivAt_legendreEc_sqrt_one_sub hm).fun_sub
    ((hasDerivAt_id m).fun_mul (hasDerivAt_legendreK_sqrt_one_sub hm))).const_mul
    (-(1 / 2 : ℝ))).congr_deriv ?_
  have hm0 : m ≠ 0 := hm.1.ne'
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.2.ne'
  dsimp only [id_eq]; field_simp [hm0, hm1]; ring

private lemma tendsto_sqrt_one_sub_nhdsLT_one :
    Tendsto (fun m : ℝ ↦ √(1 - m)) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (by fun_prop : Continuous fun m : ℝ ↦ √(1 - m)).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with m hm
    exact (Real.sqrt_lt' one_pos).mpr (by linarith [hm.1])

private lemma tendsto_sqrt_nhdsGT_zero :
    Tendsto (fun m : ℝ ↦ √m) (𝓝[>] 0) (𝓝 0) := by
  have h := (by fun_prop : Continuous fun m : ℝ ↦ √m).tendsto 0
  simpa using h.mono_left nhdsWithin_le_nhds

private lemma tendsto_legendreK_sqrt_nhdsGT_zero :
    Tendsto (fun m : ℝ ↦ TauCeti.Real.legendreK √m) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have hc : ContinuousWithinAt TauCeti.Real.legendreK {k : ℝ | k ^ 2 < 1} 0 :=
    TauCeti.Real.continuousOn_legendreK 0 (by norm_num)
  rw [ContinuousWithinAt, TauCeti.Real.legendreK_zero] at hc
  refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_sqrt_nhdsGT_zero ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with m hm
  change √m ∈ {k : ℝ | k ^ 2 < 1}
  rw [Set.mem_ofPred_eq, Real.sq_sqrt hm.1.le]
  exact hm.2

private lemma tendsto_diff_nhdsGT_zero :
    Tendsto (fun m : ℝ ↦ logCandY m - TauCeti.Real.legendreK √(1 - m)) (𝓝[>] 0) (𝓝 0) := by
  have hK_as : Tendsto
      (fun m : ℝ ↦ TauCeti.Real.legendreK √(1 - m) - (Real.log 4 - (1 / 2 : ℝ) * Real.log m))
      (𝓝[>] 0) (𝓝 0) := by
    have h := TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp
      tendsto_sqrt_one_sub_nhdsLT_one
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with m hm
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (by linarith [hm.2]), sub_sub_cancel,
      Real.log_div (by norm_num) (Real.sqrt_pos.mpr hm.1).ne', Real.log_sqrt hm.1.le]
    ring
  have hY_as : Tendsto
      (fun m : ℝ ↦ logCandY m - (Real.log 4 - (1 / 2 : ℝ) * Real.log m)) (𝓝[>] 0) (𝓝 0) := by
    have hP0 := hasDerivAt_ellipticKSeriesP_re (m := 0) (by norm_num)
    have hslope : Tendsto
        (fun m : ℝ ↦ m⁻¹ * ((ellipticKSeriesP (m : ℂ)).re - (ellipticKSeriesP 0).re))
        (𝓝[>] 0) (𝓝 (deriv ellipticKSeriesP 0).re) := by
      simpa using hP0.tendsto_slope_zero_right
    have hmlog : Tendsto (fun m : ℝ ↦ Real.log m * m) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.rpow_one] using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hterm1 : Tendsto
        (fun m : ℝ ↦ ((ellipticKSeriesP (m : ℂ)).re + 1 / 2) * Real.log m) (𝓝[>] 0) (𝓝 0) := by
      have hm := hslope.mul hmlog
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with m hm
      have hp0 : (ellipticKSeriesP 0).re = -(1 / 2 : ℝ) := by simp [ellipticKSeriesP_zero]
      rw [hp0]
      have hm0 : m ≠ 0 := hm.1.ne'
      field_simp [hm0]; ring
    have hterm2 : Tendsto (fun m : ℝ ↦ (ellipticKSeriesQ (m : ℂ)).re - Real.log 4)
        (𝓝[>] 0) (𝓝 0) := by
      have hcont := (analyticOnNhd_ellipticKSeriesQ_re 0 (by norm_num)).continuousAt
      have hq0 : (ellipticKSeriesQ ((0 : ℝ) : ℂ)).re = Real.log 4 := by
        rw [Complex.ofReal_zero, ellipticKSeriesQ_zero, Complex.ofReal_re]
      have hs := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).sub_const (Real.log 4)
      rwa [hq0, sub_self] at hs
    have hadd := hterm1.add hterm2
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with m _
    simp only [logCandY]; ring
  have hsub := hY_as.sub hK_as
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with m _
  ring

/-- Exact logarithmic expansion of $K(\sqrt{1 - m})$ for $m \in (0, 1)$:
$K(\sqrt{1 - m}) = \mathrm{Re}\,P_K(m)\,\log m + \mathrm{Re}\,Q_K(m)$. -/
theorem legendreK_sqrt_one_sub_eq {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK √(1 - m) =
      (ellipticKSeriesP (m : ℂ)).re * Real.log m + (ellipticKSeriesQ (m : ℂ)).re := by
  let u1 := fun x : ℝ ↦ TauCeti.Real.legendreK √x
  let u2 := fun x : ℝ ↦ TauCeti.Real.legendreK √(1 - x)
  let fluxU1 := fun x : ℝ ↦ (1 / 2 : ℝ) * (TauCeti.Real.legendreEc √x - (1 - x) * u1 x)
  let fluxU2 := fun x : ℝ ↦ -(1 / 2 : ℝ) * (TauCeti.Real.legendreEc √(1 - x) - x * u2 x)
  let W := fun x : ℝ ↦ (logCandYFlux x - fluxU2 x) * u1 x - (logCandY x - u2 x) * fluxU1 x
  have hW_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 x := by
    intro x hx
    have hderiv := (((hasDerivAt_logCandYFlux hx).fun_sub
      (hasDerivAt_selfAdjoint_legendreK_sqrt_one_sub hx)).fun_mul
      (hasDerivAt_legendreK_sqrt hx)).fun_sub
      (((hasDerivAt_logCandY hx).fun_sub (hasDerivAt_legendreK_sqrt_one_sub hx)).fun_mul
      (hasDerivAt_selfAdjoint_legendreK_sqrt hx))
    refine hderiv.congr_deriv ?_
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    field_simp [hx0, hx1]; ring
  have hW_lim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have hc1 : Continuous (fun x : ℝ ↦ 1 - x) := continuous_const.sub continuous_id
    have hYF_lim : Tendsto logCandYFlux (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
      have hmlog : Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.rpow_one] using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have hP'c := (analyticOnNhd_real_re_of_complex
        analyticOnNhd_ellipticKSeriesP.deriv 0 (by norm_num)).continuousAt
      have hQ'c := (analyticOnNhd_real_re_of_complex
        analyticOnNhd_ellipticKSeriesQ.deriv 0 (by norm_num)).continuousAt
      have hPc := (analyticOnNhd_ellipticKSeriesP_re 0 (by norm_num)).continuousAt
      have hc2 : Continuous (fun x : ℝ ↦ x * (1 - x)) := continuous_id.mul hc1
      have h1 := ((hc1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
        (hP'c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))).mul hmlog
      have h2 := (hc1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
        (hPc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      have hp0 : (ellipticKSeriesP ((0 : ℝ) : ℂ)).re = -(1 / 2 : ℝ) := by
        rw [Complex.ofReal_zero]; simp [ellipticKSeriesP_zero]
      rw [sub_zero, hp0, one_mul] at h2
      have h3 := (hc2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
        (hQ'c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      rw [sub_zero, mul_one, zero_mul] at h3
      rw [mul_zero] at h1
      have hsum := (h1.add h2).add h3
      rw [zero_add, add_zero] at hsum
      refine hsum.congr fun x ↦ ?_
      simp only [logCandYFlux]; ring
    have hU2F_lim : Tendsto fluxU2 (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ))) := by
      have hE := (TauCeti.Real.tendsto_legendreEc_nhds_one.mono_left
        nhdsWithin_le_nhds).comp tendsto_sqrt_one_sub_nhdsLT_one
      have hK := TauCeti.Real.tendsto_one_sub_sq_mul_legendreK_nhdsLT_one.comp
        tendsto_sqrt_one_sub_nhdsLT_one
      have hK' : Tendsto (fun x : ℝ ↦ x * u2 x) (𝓝[>] 0) (𝓝 0) := by
        refine hK.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
        dsimp only [Function.comp_apply, u2]
        rw [Real.sq_sqrt (by linarith [hx.2]), sub_sub_cancel]
      simpa [fluxU2] using (hE.sub hK').const_mul (-(1 / 2 : ℝ))
    have hU1F_lim : Tendsto fluxU1 (𝓝[>] 0) (𝓝 0) := by
      have hE : Tendsto (fun x : ℝ ↦ TauCeti.Real.legendreEc √x) (𝓝[>] 0) (𝓝 (π / 2)) := by
        have ht := (TauCeti.Real.continuous_legendreEc.tendsto 0).comp tendsto_sqrt_nhdsGT_zero
        simpa [Function.comp_def, TauCeti.Real.legendreEc_zero] using ht
      have h1K := (hc1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul
        tendsto_legendreK_sqrt_nhdsGT_zero
      rw [sub_zero, one_mul] at h1K
      simpa [fluxU1] using (hE.sub h1K).const_mul (1 / 2 : ℝ)
    simpa [W] using ((hYF_lim.sub hU2F_lim).mul tendsto_legendreK_sqrt_nhdsGT_zero).sub
      (tendsto_diff_nhdsGT_zero.mul hU1F_lim)
  have hW_zero : ∀ x ∈ Ioo (0 : ℝ) 1, W x = 0 := fun x hx ↦
    tendsto_nhds_unique (tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
      exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun z hz ↦ (hW_deriv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hW_deriv z hz).deriv) hx hy)) hW_lim
  let q := fun x : ℝ ↦ (logCandY x - u2 x) / u1 x
  have hq_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt q 0 x := by
    intro x hx
    have hu1_pos : 0 < u1 x := by
      apply TauCeti.Real.legendreK_pos; rw [Real.sq_sqrt hx.1.le]; exact hx.2
    refine (((hasDerivAt_logCandY hx).fun_sub (hasDerivAt_legendreK_sqrt_one_sub hx)).fun_div
      (hasDerivAt_legendreK_sqrt hx) hu1_pos.ne').congr_deriv ?_
    have hWx := hW_zero x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hq_num : ((logCandYFlux x / (x * (1 - x)) -
        -(TauCeti.Real.legendreEc √(1 - x) - x * u2 x) / (2 * x * (1 - x))) * u1 x -
        (logCandY x - u2 x) * ((TauCeti.Real.legendreEc √x - (1 - x) * u1 x) /
          (2 * x * (1 - x)))) / (u1 x) ^ 2 =
        W x / (x * (1 - x) * (u1 x) ^ 2) := by
      dsimp only [W, fluxU1, fluxU2]; field_simp [hx0, hx1]
    rw [hq_num, hWx, zero_div]
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have hpi : π / 2 ≠ 0 := by positivity
    simpa [q, Pi.div_def] using tendsto_diff_nhdsGT_zero.div tendsto_legendreK_sqrt_nhdsGT_zero hpi
  have hqm : q m = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hq_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hq_deriv z hz).deriv) hm hy)) hq_lim
  have hu1_pos : 0 < u1 m := by
    apply TauCeti.Real.legendreK_pos; rw [Real.sq_sqrt hm.1.le]; exact hm.2
  rw [div_eq_zero_iff] at hqm
  exact (sub_eq_zero.mp (hqm.resolve_right hu1_pos.ne')).symm

private lemma deriv_im_eq_zero_of_succ_pow {c : ℕ → ℝ} {C : ℝ} (k : ℕ)
    (hc : ∀ n : ℕ, ‖((n : ℂ) + 1) * (c (n + 1) : ℂ)‖ ≤ C * ((n : ℝ) + 1) ^ k)
    {m : ℝ} (hm : ‖(m : ℂ)‖ < 1) :
    (∑' n : ℕ, ((n : ℂ) + 1) * (c (n + 1) : ℂ) * (m : ℂ) ^ n).im = 0 := by
  have hs : Summable fun n : ℕ ↦ ((((n : ℝ) + 1) * c (n + 1) : ℝ) : ℂ) * (m : ℂ) ^ n := by
    refine (hasSum_of_succ_pow (C := C) k (fun n ↦ ?_) hm).summable
    simpa [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
      using hc n
  rw [show (∑' n : ℕ, ((n : ℂ) + 1) * (c (n + 1) : ℂ) * (m : ℂ) ^ n) =
      ∑' n : ℕ, ((((n : ℝ) + 1) * c (n + 1) : ℝ) : ℂ) * (m : ℂ) ^ n from
    tsum_congr fun n ↦ by push_cast; ring]
  exact im_tsum_of_real hs

/-- Exact logarithmic expansion of $E(\sqrt{1 - m})$ for $m \in (0, 1)$:
$E(\sqrt{1 - m}) = \mathrm{Re}\,P_E(m)\,\log m + \mathrm{Re}\,Q_E(m)$. -/
theorem legendreEc_sqrt_one_sub_eq {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreEc √(1 - m) =
      (ellipticESeriesP (m : ℂ)).re * Real.log m + (ellipticESeriesQ (m : ℂ)).re := by
  have heq : EqOn (fun x : ℝ ↦ TauCeti.Real.legendreK √(1 - x)) logCandY (Ioo 0 1) :=
    fun x hx ↦ legendreK_sqrt_one_sub_eq hx
  have hderiv_eq := (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hm)).deriv_eq
  rw [(hasDerivAt_legendreK_sqrt_one_sub hm).deriv, (hasDerivAt_logCandY hm).deriv] at hderiv_eq
  have hm0 : m ≠ 0 := hm.1.ne'
  have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr hm.2.ne'
  have hK : TauCeti.Real.legendreK √(1 - m) = logCandY m := legendreK_sqrt_one_sub_eq hm
  have hE_from_flux : TauCeti.Real.legendreEc √(1 - m) = m * logCandY m - 2 * logCandYFlux m := by
    have h := congrArg (fun t ↦ t * (2 * m * (1 - m))) hderiv_eq
    field_simp [hm0, hm1] at h; rw [hK] at h; linarith
  rw [hE_from_flux]
  have hm_oo : m ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hm.1], hm.2⟩
  have hm_abs := norm_ofReal_lt_one_of_mem hm_oo
  have himP := ellipticKSeriesP_im_eq_zero hm_oo
  have himQ := ellipticKSeriesQ_im_eq_zero hm_oo
  have himP' : (deriv ellipticKSeriesP (m : ℂ)).im = 0 := by
    rw [(hasDerivAt_ellipticKSeriesP hm_abs).deriv]
    have him := deriv_im_eq_zero_of_succ_pow 1 norm_coeffC_deriv_le hm_abs
    simp only [Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
      neg_zero, zero_mul, him, mul_zero, add_zero]
  have himQ' : (deriv ellipticKSeriesQ (m : ℂ)).im = 0 := by
    rw [(hasDerivAt_ellipticKSeriesQ hm_abs).deriv]
    have him := deriv_im_eq_zero_of_succ_pow 2 norm_coeffD_deriv_le hm_abs
    simp only [Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
      neg_zero, zero_mul, him, mul_zero, add_zero]
  have hPE : (ellipticESeriesP (m : ℂ)).re =
      m * ((ellipticKSeriesP (m : ℂ)).re - 2 * (1 - m) * (deriv ellipticKSeriesP (m : ℂ)).re) := by
    rw [ellipticESeriesP_def]; simp [Complex.mul_re, Complex.sub_re, himP, himP']
  have hQE : (ellipticESeriesQ (m : ℂ)).re =
      m * ((ellipticKSeriesQ (m : ℂ)).re - 2 * (1 - m) * (deriv ellipticKSeriesQ (m : ℂ)).re) -
        2 * (1 - m) * (ellipticKSeriesP (m : ℂ)).re := by
    rw [ellipticESeriesQ_def]; simp [Complex.mul_re, Complex.sub_re, himP, himQ, himQ']
  rw [hPE, hQE]; simp only [logCandY, logCandYFlux]; ring

/-- Small-modulus Taylor series bridge: for $|k| < 1$,
$K(k) = -\pi\,\mathrm{Re}\,P_K(k^2)$. -/
theorem legendreK_eq_ellipticKSeriesP {k : ℝ} (hk : k ^ 2 < 1) :
    TauCeti.Real.legendreK k = -Real.pi * (ellipticKSeriesP ((k ^ 2 : ℝ) : ℂ)).re := by
  rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk]
  have hk2_abs : ‖((k ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]; exact hk
  have hsum_R : HasSum (fun n : ℕ ↦ logExpansionCoeffC n * (k ^ 2) ^ n)
      (₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (k ^ 2)) := by
    refine (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
      (by rw [Real.norm_of_nonneg (sq_nonneg k)]; exact hk)).congr_fun fun n ↦ ?_
    rw [logExpansionCoeffC_eq_ordinaryHypergeometricCoefficient]
  have hsum_C : HasSum (fun n : ℕ ↦ (logExpansionCoeffC n : ℂ) * ((k ^ 2 : ℝ) : ℂ) ^ n)
      (₂F₁ (1 / 2 : ℂ) (1 / 2) 1 ((k ^ 2 : ℝ) : ℂ)) := by
    refine (hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2) 1 hk2_abs).congr_fun fun n ↦ ?_
    rw [ofReal_logExpansionCoeffC_eq_ordinaryHypergeometricCoefficient]
  have hofReal : HasSum (fun n : ℕ ↦ (logExpansionCoeffC n : ℂ) * ((k ^ 2 : ℝ) : ℂ) ^ n)
      (((₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (k ^ 2) : ℝ) : ℂ)) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using Complex.ofRealCLM.hasSum hsum_R
  have hre : (ellipticKSeriesP ((k ^ 2 : ℝ) : ℂ)).re =
      -(1 / 2 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (k ^ 2) := by
    rw [ellipticKSeriesP_eq_ordinaryHypergeometric hk2_abs, hsum_C.unique hofReal]; simp
  rw [hre]; ring

/-- Small-modulus Taylor series bridge for $m \in [0, 1)$:
$K(\sqrt{m}) = -\pi\,\mathrm{Re}\,P_K(m)$. -/
theorem legendreK_sqrt_eq {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    TauCeti.Real.legendreK √m = -Real.pi * (ellipticKSeriesP (m : ℂ)).re := by
  have hm_sq : (√m) ^ 2 < 1 := by rw [Real.sq_sqrt hm0]; exact hm1
  simpa [Real.sq_sqrt hm0] using legendreK_eq_ellipticKSeriesP hm_sq

/-- Leading logarithmic asymptotic as $m \to 0^+$:
$K(\sqrt{1 - m}) + \frac{1}{2}\log m \to \log 4$. -/
theorem tendsto_legendreK_sqrt_one_sub_add_half_log :
    Tendsto (fun m : ℝ ↦ TauCeti.Real.legendreK √(1 - m) + (1 / 2 : ℝ) * Real.log m)
      (𝓝[>] 0) (𝓝 (Real.log 4)) := by
  have h := TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp
    tendsto_sqrt_one_sub_nhdsLT_one
  have h2 : Tendsto (fun m : ℝ ↦
      (TauCeti.Real.legendreK √(1 - m) + (1 / 2 : ℝ) * Real.log m) - Real.log 4)
      (𝓝[>] 0) (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with m hm
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (by linarith [hm.2]), sub_sub_cancel,
      Real.log_div (by norm_num) (Real.sqrt_pos.mpr hm.1).ne', Real.log_sqrt hm.1.le]
    ring
  simpa using h2.add_const (Real.log 4)

/-- Limiting value at modulus one: $E(\sqrt{1 - m}) \to 1$ as $m \to 0^+$. -/
theorem tendsto_legendreEc_sqrt_one_sub_nhdsGT_zero :
    Tendsto (fun m : ℝ ↦ TauCeti.Real.legendreEc √(1 - m)) (𝓝[>] 0) (𝓝 1) :=
  (TauCeti.Real.tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds).comp
    tendsto_sqrt_one_sub_nhdsLT_one

/-! ### 7. Nontrivial Positive and Boundary Sharpness Witnesses -/

/-- Self-complementary positive witness at $m = 1 / 2$ ($k = 1 / \sqrt{2}$):
the $K$-expansion evaluates to $K(1 / \sqrt{2})$. -/
private theorem witness_legendreK_one_half :
    (ellipticKSeriesP ((1 / 2 : ℝ) : ℂ)).re * Real.log (1 / 2) +
      (ellipticKSeriesQ ((1 / 2 : ℝ) : ℂ)).re =
      TauCeti.Real.legendreK (1 / √2) := by
  have h := (legendreK_sqrt_one_sub_eq (m := 1 / 2) (by norm_num)).symm
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one] at h

/-- Self-complementary positive witness at $m = 1 / 2$: the $E$-expansion evaluates to
$E(1 / \sqrt{2}) = \frac{1}{2} K(1 / \sqrt{2}) + \frac{\pi}{4 K(1 / \sqrt{2})}$. -/
private theorem witness_legendreEc_one_half :
    (ellipticESeriesP ((1 / 2 : ℝ) : ℂ)).re * Real.log (1 / 2) +
      (ellipticESeriesQ ((1 / 2 : ℝ) : ℂ)).re =
      TauCeti.Real.legendreK (1 / √2) / 2 + Real.pi / (4 * TauCeti.Real.legendreK (1 / √2)) := by
  have h := (legendreEc_sqrt_one_sub_eq (m := 1 / 2) (by norm_num)).symm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one,
    TauCeti.Real.legendreEc_one_div_sqrt_two] at h
  exact h

/-- Strict sign witness at $m = 0$: $\mathrm{Re}\,P_K(0) < 0$ and
$\mathrm{Re}\,Q_K(0) > 0$. -/
private theorem witness_series_signs_at_zero :
    (ellipticKSeriesP 0).re < 0 ∧ 0 < (ellipticKSeriesQ 0).re := by
  refine ⟨?_, ?_⟩
  · rw [ellipticKSeriesP_zero]; norm_num
  · rw [ellipticKSeriesQ_zero, Complex.ofReal_re]; exact Real.log_pos (by norm_num)

/-- Boundary non-extension counterexample at $m = 0$: while the totalized formula
$\mathrm{Re}\,P_K(0)\,\log 0 + \mathrm{Re}\,Q_K(0)$ equals $\log 4$, the function
$m \mapsto K(\sqrt{1 - m})$ diverges to $+\infty$ as $m \to 0^+$, so no continuous extension
matches the formula at $m = 0$. -/
private theorem witness_legendreK_blowup_at_zero :
    Tendsto (fun m : ℝ ↦ TauCeti.Real.legendreK √(1 - m)) (𝓝[>] 0) atTop ∧
      (ellipticKSeriesP 0).re * Real.log 0 + (ellipticKSeriesQ 0).re = Real.log 4 := by
  refine ⟨?_, ?_⟩
  · have hhalf : Tendsto (fun m : ℝ ↦ -(1 / 2 : ℝ) * Real.log m) (𝓝[>] 0) atTop := by
      have hmul := Tendsto.const_mul_atBot_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)
        Real.tendsto_log_nhdsGT_zero
      simpa [neg_div] using hmul
    refine (tendsto_legendreK_sqrt_one_sub_add_half_log.add_atTop hhalf).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m _
    ring
  · rw [ellipticKSeriesP_zero, ellipticKSeriesQ_zero, Real.log_zero, mul_zero, zero_add,
      Complex.ofReal_re]

end

end PaperLib.EllipticIntegral
