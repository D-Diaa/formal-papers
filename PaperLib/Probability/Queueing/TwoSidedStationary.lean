module

public import PaperLib.Probability.Queueing.BirthDeath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Sided Stationary Law, Pure-Death Ratio Limits, and Occupation Averaging

Extends `PaperLib.Probability.Queueing.BirthDeath` with pure-death emptying-time ratio limits
under fluid scaling, the explicit four-parameter geometric stationary distribution on $\mathbb{Z}$
(detailed balance, global balance $\mathcal{L}^* \nu = 0$, half-line mass bridges, uniqueness, and
ergodic / non-ergodic witnesses), fluid-scaled $L^2$ vanishing and Chebyshev convergence in
probability on arbitrary measure spaces, and stochastic occupation-integral averaging on $[t_1,
t_2]$ against fixed continuous and uniformly convergent integrands.

## Main declarations

- **Pure-death ratio limits**: `pureDeathHoldingTime_nonneg`, `pureDeathClearingTime_nonneg`,
  `pureDeathEmptyingTime_nonneg`, `pureDeathEmptyingTime_pos`,
  `tendsto_pureDeathEmptyingTime_div_log_div`, `tendsto_pureDeathEmptyingTime_div_log_natCast`.
- **Two-sided stationary distribution on $\mathbb{Z}$**: `one_sub_twoSidedErgodicPosProb`,
  `twoSidedStationaryWeight`, `twoSidedStationaryNormConst`, `twoSidedStationaryDist`,
  `twoSidedStationaryDist_detailed_balance`, `twoSidedStationaryDist_global_balance`,
  `tsum_twoSidedStationaryDist_pos_eq_ergodicPosProb`,
  `tsum_twoSidedStationaryDist_nonpos_eq_one_sub`,
  `eq_twoSidedStationaryDist_of_hasSum_detailed_balance`.
- **Fluid-scaled $L^2$ vanishing**: `integral_sq_div_natCast_eq`, `integral_sq_div_natCast_le`,
  `tendsto_integral_sq_div_natCast_zero`, `tendsto_integral_sq_div_natCast_zero_of_div_sq`,
  `measure_abs_div_natCast_ge_le`, `tendsto_measure_abs_div_natCast_ge_zero`.
- **Occupation-integral averaging**: `tendsto_intervalIntegral_subinterval_of_occupation`,
  `tendsto_intervalIntegral_mul_continuousOn`, `tendsto_intervalIntegral_mul_of_tendsto_uniform`,
  `tendsto_intervalIntegral_mul_of_continuousOn_tendsto_uniform`,
  `tendsto_intervalIntegral_mul_const`, `tendsto_intervalIntegral_mul_continuousOn_const_limit`,
  `tendsto_intervalIntegral_mul_const_of_const_limit`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ## Section 1: Pure-death asymptotic ratio limits -/

section PureDeathAsymptotics

/-- `ProbabilityTheory.pureDeathHoldingTime` is nonnegative for $\mu \ge 0$. -/
theorem pureDeathHoldingTime_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) :
    0 ≤ pureDeathHoldingTime μ j := by
  rw [pureDeathHoldingTime_apply]; exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg j) hμ)

/-- `ProbabilityTheory.pureDeathClearingTime` is nonnegative for $\mu \ge 0$. -/
theorem pureDeathClearingTime_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (N K : ℕ) :
    0 ≤ pureDeathClearingTime μ N K := by
  rw [pureDeathClearingTime_apply]
  exact Finset.sum_nonneg fun j _ ↦ pureDeathHoldingTime_nonneg hμ j

/-- `ProbabilityTheory.pureDeathEmptyingTime` is nonnegative for $\mu \ge 0$. -/
theorem pureDeathEmptyingTime_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    0 ≤ pureDeathEmptyingTime μ N := pureDeathClearingTime_nonneg hμ N 0

/-- `ProbabilityTheory.pureDeathEmptyingTime` is strictly positive for $N \ge 1$ and $\mu > 0$. -/
theorem pureDeathEmptyingTime_pos {μ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hμ : 0 < μ) :
    0 < pureDeathEmptyingTime μ N := by
  rw [pureDeathEmptyingTime_apply]
  refine Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_Icc.mpr hN)
  rw [pureDeathHoldingTime_apply]
  exact one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) hμ)

private lemma tendsto_natCast_atTop_of_tendsto_div_pos {Z : ℕ → ℕ} {z₀ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ)) atTop (𝓝 z₀)) (hz₀ : 0 < z₀) :
    Tendsto (fun n : ℕ ↦ (Z n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (half_pos hz₀) tendsto_natCast_atTop_atTop)
  filter_upwards [hZ.eventually (eventually_gt_nhds (half_lt_self hz₀)),
    eventually_ge_atTop (1 : ℕ)] with n h1 hn
  exact le_of_lt ((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp h1)

/-- General ratio limit: if $Z_n \to +\infty$ and $\mu > 0$, then
$T^{\mathrm{empty}}_\mu(Z_n) / (\log(Z_n) / \mu) \to 1$. -/
theorem tendsto_pureDeathEmptyingTime_div_log_div_of_atTop {Z : ℕ → ℕ} {μ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ)) atTop atTop) (hμ : 0 < μ) :
    Tendsto (fun n ↦ pureDeathEmptyingTime μ (Z n) / (Real.log (Z n : ℝ) / μ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n ↦ Real.log (Z n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hZ
  have hinv : Tendsto (fun n ↦ 1 / Real.log (Z n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hbound : ∀ᶠ n : ℕ in atTop,
      |pureDeathEmptyingTime μ (Z n) / (Real.log (Z n : ℝ) / μ) - 1| ≤
        1 / Real.log (Z n : ℝ) := by
    filter_upwards [hZ.eventually (eventually_ge_atTop 2),
      hlog.eventually (eventually_gt_atTop 0)] with n hZ2 hlog_pos
    have hZ1 : 1 ≤ Z n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Z n : ℝ))
    have hden_pos : 0 < Real.log (Z n : ℝ) / μ := div_pos hlog_pos hμ
    rw [show pureDeathEmptyingTime μ (Z n) / (Real.log (Z n : ℝ) / μ) - 1 =
        (pureDeathEmptyingTime μ (Z n) - Real.log (Z n : ℝ) / μ) / (Real.log (Z n : ℝ) / μ) by
        field_simp [hden_pos.ne'], abs_div, abs_of_pos hden_pos]
    calc |pureDeathEmptyingTime μ (Z n) - Real.log (Z n : ℝ) / μ| / (Real.log (Z n : ℝ) / μ)
        ≤ (1 / μ) / (Real.log (Z n : ℝ) / μ) :=
          div_le_div_of_nonneg_right (abs_pureDeathEmptyingTime_sub_log_div_le hZ1 hμ) hden_pos.le
      _ = 1 / Real.log (Z n : ℝ) := by field_simp [hμ.ne', hlog_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv)
    (hbound.mono fun _ hn ↦ by linarith [(abs_le.mp hn).1])
    (hbound.mono fun _ hn ↦ by linarith [(abs_le.mp hn).2])

/-- Fluid-scaling ratio limit relative to $\log(Z_n) / \mu$: if $Z_n / n \to z_0 > 0$ and
$\mu > 0$, then $T^{\mathrm{empty}}_\mu(Z_n) / (\log(Z_n) / \mu) \to 1$. -/
theorem tendsto_pureDeathEmptyingTime_div_log_div {Z : ℕ → ℕ} {z₀ μ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ)) atTop (𝓝 z₀)) (hz₀ : 0 < z₀) (hμ : 0 < μ) :
    Tendsto (fun n ↦ pureDeathEmptyingTime μ (Z n) / (Real.log (Z n : ℝ) / μ)) atTop (𝓝 1) :=
  tendsto_pureDeathEmptyingTime_div_log_div_of_atTop
    (tendsto_natCast_atTop_of_tendsto_div_pos hZ hz₀) hμ

/-- Fluid-scaling ratio limit relative to $\log(n) / \mu$: if $Z_n / n \to z_0 > 0$ and $\mu > 0$,
then $T^{\mathrm{empty}}_\mu(Z_n) / (\log(n) / \mu) \to 1$. -/
theorem tendsto_pureDeathEmptyingTime_div_log_natCast {Z : ℕ → ℕ} {z₀ μ : ℝ}
    (hZ : Tendsto (fun n : ℕ ↦ (Z n : ℝ) / (n : ℝ)) atTop (𝓝 z₀)) (hz₀ : 0 < z₀) (hμ : 0 < μ) :
    Tendsto (fun n ↦ pureDeathEmptyingTime μ (Z n) / (Real.log (n : ℝ) / μ)) atTop (𝓝 1) := by
  have h1 := tendsto_pureDeathEmptyingTime_div_log_div hZ hz₀ hμ
  have hZ_top := tendsto_natCast_atTop_of_tendsto_div_pos hZ hz₀
  have hlogZ_top : Tendsto (fun n : ℕ ↦ Real.log (Z n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hZ_top
  have hlogn_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_err : Tendsto (fun n : ℕ ↦ Real.log ((Z n : ℝ) / (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) := ((Real.continuousAt_log hz₀.ne').tendsto.comp hZ).div_atTop hlogn_top
  have hsum : Tendsto (fun n : ℕ ↦ Real.log ((Z n : ℝ) / (n : ℝ)) / Real.log (n : ℝ) + 1)
      atTop (𝓝 1) := by simpa only [zero_add] using hlog_err.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (Z n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    refine hsum.congr' ?_
    filter_upwards [hZ_top.eventually (eventually_gt_atTop 0), eventually_ge_atTop (2 : ℕ),
      hlogn_top.eventually (eventually_gt_atTop 0)] with n hZn_pos hn2 hlogn_pos
    rw [Real.log_div hZn_pos.ne' (Nat.cast_pos.mpr (by omega)).ne']
    field_simp [hlogn_pos.ne']; ring
  have hprod : Tendsto (fun n : ℕ ↦ (pureDeathEmptyingTime μ (Z n) / (Real.log (Z n : ℝ) / μ)) *
      (Real.log (Z n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one] using h1.mul hlog_ratio
  refine hprod.congr' ?_
  filter_upwards [hlogZ_top.eventually (eventually_gt_atTop 0),
    hlogn_top.eventually (eventually_gt_atTop 0)] with n hlogZ_pos hlogn_pos
  field_simp [hμ.ne', hlogZ_pos.ne', hlogn_pos.ne']

end PureDeathAsymptotics

/-! ## Section 2: Detailed-balance geometric stationary distribution on `ℤ` -/

section TwoSidedStationary

/-- Complementary ergodic probability via $M/M/1$ mean busy periods. -/
theorem one_sub_twoSidedErgodicPosProb_eq_busyPeriod_div {lamPos muPos lamNeg muNeg : ℝ}
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    1 - twoSidedErgodicPosProb lamPos muPos lamNeg muNeg =
      mm1MeanBusyPeriod muNeg lamNeg /
        (mm1MeanBusyPeriod lamPos muPos + mm1MeanBusyPeriod muNeg lamNeg) := by
  have hp := mm1MeanBusyPeriod_pos (sub_neg.mp hr.1)
  have hn := mm1MeanBusyPeriod_pos (sub_pos.mp hr.2)
  rw [twoSidedErgodicPosProb_apply]; field_simp [(add_pos hp hn).ne']; ring

/-- Complementary ergodic probability equals
$-(\lambda^+ - \mu^+) / ((\lambda^- - \mu^-) - (\lambda^+ - \mu^+))$. -/
theorem one_sub_twoSidedErgodicPosProb {lamPos muPos lamNeg muNeg : ℝ}
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    1 - twoSidedErgodicPosProb lamPos muPos lamNeg muNeg =
      -(lamPos - muPos) / ((lamNeg - muNeg) - (lamPos - muPos)) := by
  rw [twoSidedErgodicPosProb_eq_div hr]; field_simp [(sub_pos.mpr (hr.1.trans hr.2)).ne']; ring

/-- Unnormalized geometric stationary weight on $\mathbb{Z}$ normalized by $w(0) = 1$:
$w(k + 1) = (\lambda^- / \mu^+)(\lambda^+ / \mu^+)^k$ and $w(-k) = (\mu^- / \lambda^-)^k$. -/
noncomputable def twoSidedStationaryWeight (lamPos muPos lamNeg muNeg : ℝ) (m : ℤ) : ℝ :=
  if 0 < m then (lamNeg / muPos) * (lamPos / muPos) ^ (m - 1).toNat
  else (muNeg / lamNeg) ^ (-m).toNat

/-- Definitional evaluation of `ProbabilityTheory.twoSidedStationaryWeight`. -/
@[simp, grind =] lemma twoSidedStationaryWeight_apply (lamPos muPos lamNeg muNeg : ℝ) (m : ℤ) :
    twoSidedStationaryWeight lamPos muPos lamNeg muNeg m =
      if 0 < m then (lamNeg / muPos) * (lamPos / muPos) ^ (m - 1).toNat
      else (muNeg / lamNeg) ^ (-m).toNat := rfl

/-- Normalization at state $0$: `twoSidedStationaryWeight ... 0 = 1`. -/
@[grind =] lemma twoSidedStationaryWeight_zero (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedStationaryWeight lamPos muPos lamNeg muNeg 0 = 1 := by simp

/-- Evaluation of `ProbabilityTheory.twoSidedStationaryWeight` at positive states $k + 1$. -/
lemma twoSidedStationaryWeight_natCast_succ (lamPos muPos lamNeg muNeg : ℝ) (k : ℕ) :
    twoSidedStationaryWeight lamPos muPos lamNeg muNeg ((k : ℤ) + 1) =
      (lamNeg / muPos) * (lamPos / muPos) ^ k := by
  have hk : (0 : ℤ) < (k : ℤ) + 1 := by omega
  simp [twoSidedStationaryWeight_apply, hk]

/-- Evaluation of `ProbabilityTheory.twoSidedStationaryWeight` at state $1$. -/
lemma twoSidedStationaryWeight_one (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedStationaryWeight lamPos muPos lamNeg muNeg 1 = lamNeg / muPos := by
  simp [twoSidedStationaryWeight_apply]

/-- Evaluation of `ProbabilityTheory.twoSidedStationaryWeight` at non-positive states $-k$. -/
lemma twoSidedStationaryWeight_neg_natCast (lamPos muPos lamNeg muNeg : ℝ) (k : ℕ) :
    twoSidedStationaryWeight lamPos muPos lamNeg muNeg (-(k : ℤ)) = (muNeg / lamNeg) ^ k := by
  simp [twoSidedStationaryWeight_apply]

/-- Normalizing constant $Z = \lambda^-(E_{\mathrm{busy}}(\lambda^+, \mu^+) +
E_{\mathrm{busy}}(\mu^-, \lambda^-))$ of `ProbabilityTheory.twoSidedStationaryWeight`. -/
noncomputable def twoSidedStationaryNormConst (lamPos muPos lamNeg muNeg : ℝ) : ℝ :=
  lamNeg * (mm1MeanBusyPeriod lamPos muPos + mm1MeanBusyPeriod muNeg lamNeg)

/-- Definitional evaluation of `ProbabilityTheory.twoSidedStationaryNormConst`. -/
@[simp, grind =] lemma twoSidedStationaryNormConst_apply (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedStationaryNormConst lamPos muPos lamNeg muNeg =
      lamNeg * (mm1MeanBusyPeriod lamPos muPos + mm1MeanBusyPeriod muNeg lamNeg) := rfl

/-- Normalized two-sided geometric stationary distribution $\nu(m) = w(m) / Z$ on $\mathbb{Z}$. -/
noncomputable def twoSidedStationaryDist (lamPos muPos lamNeg muNeg : ℝ) (m : ℤ) : ℝ :=
  twoSidedStationaryWeight lamPos muPos lamNeg muNeg m /
    twoSidedStationaryNormConst lamPos muPos lamNeg muNeg

/-- Definitional evaluation of `ProbabilityTheory.twoSidedStationaryDist`. -/
@[simp, grind =] lemma twoSidedStationaryDist_apply (lamPos muPos lamNeg muNeg : ℝ) (m : ℤ) :
    twoSidedStationaryDist lamPos muPos lamNeg muNeg m =
      twoSidedStationaryWeight lamPos muPos lamNeg muNeg m /
        twoSidedStationaryNormConst lamPos muPos lamNeg muNeg := rfl

/-- Evaluation of `ProbabilityTheory.twoSidedStationaryDist` at state $0$. -/
lemma twoSidedStationaryDist_zero (lamPos muPos lamNeg muNeg : ℝ) :
    twoSidedStationaryDist lamPos muPos lamNeg muNeg 0 =
      1 / twoSidedStationaryNormConst lamPos muPos lamNeg muNeg := by
  rw [twoSidedStationaryDist_apply, twoSidedStationaryWeight_zero]

section StationaryProperties

variable {lamPos muPos lamNeg muNeg : ℝ}

/-- Nonnegativity of `ProbabilityTheory.twoSidedStationaryWeight`. -/
theorem twoSidedStationaryWeight_nonneg (hlamPos : 0 ≤ lamPos) (hmuPos : 0 < muPos)
    (hlamNeg : 0 < lamNeg) (hmuNeg : 0 ≤ muNeg) (m : ℤ) :
    0 ≤ twoSidedStationaryWeight lamPos muPos lamNeg muNeg m := by
  rw [twoSidedStationaryWeight_apply]; split_ifs
  · exact mul_nonneg (div_nonneg hlamNeg.le hmuPos.le)
      (pow_nonneg (div_nonneg hlamPos hmuPos.le) _)
  · exact pow_nonneg (div_nonneg hmuNeg hlamNeg.le) _

/-- Strict positivity of `ProbabilityTheory.twoSidedStationaryWeight` for strictly positive rates.
-/
theorem twoSidedStationaryWeight_pos (hlamPos : 0 < lamPos) (hmuPos : 0 < muPos)
    (hlamNeg : 0 < lamNeg) (hmuNeg : 0 < muNeg) (m : ℤ) :
    0 < twoSidedStationaryWeight lamPos muPos lamNeg muNeg m := by
  rw [twoSidedStationaryWeight_apply]; split_ifs
  · exact mul_pos (div_pos hlamNeg hmuPos) (pow_pos (div_pos hlamPos hmuPos) _)
  · exact pow_pos (div_pos hmuNeg hlamNeg) _

/-- Detailed balance for `ProbabilityTheory.twoSidedStationaryWeight`:
$w(m)\,\lambda(m) = w(m + 1)\,\mu(m + 1)$ for all $m \in \mathbb{Z}$. -/
theorem twoSidedStationaryWeight_detailed_balance (hmuPos : 0 < muPos) (hlamNeg : 0 < lamNeg)
    (m : ℤ) :
    twoSidedStationaryWeight lamPos muPos lamNeg muNeg m * twoSidedBirthRate lamPos lamNeg m =
      twoSidedStationaryWeight lamPos muPos lamNeg muNeg (m + 1) *
        twoSidedDeathRate muPos muNeg (m + 1) := by
  by_cases hm_pos : 0 < m
  · have hm1 : 0 < m + 1 := by omega
    rw [twoSidedBirthRate_of_pos _ _ hm_pos, twoSidedDeathRate_of_pos _ _ hm1,
      twoSidedStationaryWeight_apply, twoSidedStationaryWeight_apply]
    simp only [hm_pos, hm1, ↓reduceIte, add_sub_cancel_right,
      show m.toNat = (m - 1).toNat + 1 by omega, pow_succ]
    field_simp [hmuPos.ne']
  · by_cases hm0 : m = 0
    · subst hm0
      rw [twoSidedBirthRate_of_nonpos _ _ le_rfl, twoSidedDeathRate_of_pos _ _ (by omega),
        twoSidedStationaryWeight_zero, zero_add, twoSidedStationaryWeight_one]
      field_simp [hmuPos.ne']
    · have hnot1 : ¬ (0 < m + 1) := by omega
      rw [twoSidedBirthRate_of_nonpos _ _ (by omega), twoSidedDeathRate_of_nonpos _ _ (by omega),
        twoSidedStationaryWeight_apply, twoSidedStationaryWeight_apply]
      simp only [hm_pos, hnot1, ↓reduceIte, show (-m).toNat = (-(m + 1)).toNat + 1 by omega,
        pow_succ]
      field_simp [hlamNeg.ne']

/-- Additive formula $Z = \lambda^- / (\mu^+ - \lambda^+) + \lambda^- / (\lambda^- - \mu^-)$. -/
theorem twoSidedStationaryNormConst_eq_add (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    twoSidedStationaryNormConst lamPos muPos lamNeg muNeg =
      lamNeg / (muPos - lamPos) + lamNeg / (lamNeg - muNeg) := by
  rw [twoSidedStationaryNormConst_apply, mm1MeanBusyPeriod_of_lt (sub_neg.mp hr.1),
    mm1MeanBusyPeriod_of_lt (sub_pos.mp hr.2)]; ring

/-- Strict positivity of `ProbabilityTheory.twoSidedStationaryNormConst`. -/
theorem twoSidedStationaryNormConst_pos (hlamNeg : 0 < lamNeg)
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    0 < twoSidedStationaryNormConst lamPos muPos lamNeg muNeg := by
  rw [twoSidedStationaryNormConst_apply]
  exact mul_pos hlamNeg (add_pos (mm1MeanBusyPeriod_pos (sub_neg.mp hr.1))
    (mm1MeanBusyPeriod_pos (sub_pos.mp hr.2)))

/-- Strict positivity of `ProbabilityTheory.twoSidedStationaryDist` for strictly positive ergodic
rates. -/
theorem twoSidedStationaryDist_pos (hlamPos : 0 < lamPos) (hmuPos : 0 < muPos)
    (hlamNeg : 0 < lamNeg) (hmuNeg : 0 < muNeg) (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg)
    (m : ℤ) : 0 < twoSidedStationaryDist lamPos muPos lamNeg muNeg m :=
  div_pos (twoSidedStationaryWeight_pos hlamPos hmuPos hlamNeg hmuNeg m)
    (twoSidedStationaryNormConst_pos hlamNeg hr)

/-- Positive-half-line geometric sum of `ProbabilityTheory.twoSidedStationaryWeight`. -/
theorem hasSum_twoSidedStationaryWeight_pos (hlamPos : 0 ≤ lamPos) (hmuPos : 0 < muPos)
    (hd : lamPos - muPos < 0) :
    HasSum (fun k : ℕ ↦ twoSidedStationaryWeight lamPos muPos lamNeg muNeg ((k : ℤ) + 1))
      (lamNeg / (muPos - lamPos)) := by
  have hgeom := (hasSum_geometric_of_lt_one (div_nonneg hlamPos hmuPos.le)
    ((div_lt_one hmuPos).mpr (sub_neg.mp hd))).mul_left (lamNeg / muPos)
  have hsub : muPos - lamPos ≠ 0 := (sub_pos.mpr (sub_neg.mp hd)).ne'
  rw [show (lamNeg / muPos) * (1 - lamPos / muPos)⁻¹ = lamNeg / (muPos - lamPos) by
    rw [show 1 - lamPos / muPos = (muPos - lamPos) / muPos by field_simp [hmuPos.ne'], inv_div]
    field_simp [hmuPos.ne', hsub]] at hgeom
  exact hgeom.congr_fun fun k ↦ twoSidedStationaryWeight_natCast_succ lamPos muPos lamNeg muNeg k

/-- Non-positive-half-line geometric sum of `ProbabilityTheory.twoSidedStationaryWeight`. -/
theorem hasSum_twoSidedStationaryWeight_nonpos (hlamNeg : 0 < lamNeg) (hmuNeg : 0 ≤ muNeg)
    (hd : 0 < lamNeg - muNeg) :
    HasSum (fun k : ℕ ↦ twoSidedStationaryWeight lamPos muPos lamNeg muNeg (-(k : ℤ)))
      (lamNeg / (lamNeg - muNeg)) := by
  have hgeom := hasSum_geometric_of_lt_one (div_nonneg hmuNeg hlamNeg.le)
    ((div_lt_one hlamNeg).mpr (sub_pos.mp hd))
  rw [show (1 - muNeg / lamNeg)⁻¹ = lamNeg / (lamNeg - muNeg) by
    rw [show 1 - muNeg / lamNeg = (lamNeg - muNeg) / lamNeg by field_simp [hlamNeg.ne'], inv_div]]
    at hgeom
  exact hgeom.congr_fun fun k ↦ twoSidedStationaryWeight_neg_natCast lamPos muPos lamNeg muNeg k

/-- Detailed balance for `ProbabilityTheory.twoSidedStationaryDist` at every $m \in \mathbb{Z}$. -/
theorem twoSidedStationaryDist_detailed_balance (hmuPos : 0 < muPos) (hlamNeg : 0 < lamNeg)
    (m : ℤ) :
    twoSidedStationaryDist lamPos muPos lamNeg muNeg m * twoSidedBirthRate lamPos lamNeg m =
      twoSidedStationaryDist lamPos muPos lamNeg muNeg (m + 1) *
        twoSidedDeathRate muPos muNeg (m + 1) := by
  simp only [twoSidedStationaryDist_apply, div_mul_eq_mul_div]
  rw [twoSidedStationaryWeight_detailed_balance hmuPos hlamNeg m]

/-- Global balance (adjoint Kolmogorov forward equation $\mathcal{L}^* \nu = 0$) at every
$m \in \mathbb{Z}$. -/
theorem twoSidedStationaryDist_global_balance (hmuPos : 0 < muPos) (hlamNeg : 0 < lamNeg) (m : ℤ) :
    twoSidedStationaryDist lamPos muPos lamNeg muNeg (m - 1) *
        twoSidedBirthRate lamPos lamNeg (m - 1) +
      twoSidedStationaryDist lamPos muPos lamNeg muNeg (m + 1) *
        twoSidedDeathRate muPos muNeg (m + 1) =
      twoSidedStationaryDist lamPos muPos lamNeg muNeg m *
        (twoSidedBirthRate lamPos lamNeg m + twoSidedDeathRate muPos muNeg m) := by
  have hleft := twoSidedStationaryDist_detailed_balance
    (lamPos := lamPos) (muNeg := muNeg) hmuPos hlamNeg (m - 1)
  have hright := twoSidedStationaryDist_detailed_balance
    (lamPos := lamPos) (muNeg := muNeg) hmuPos hlamNeg m
  rw [sub_add_cancel] at hleft; linear_combination hleft - hright

/-- Positive-half-line `HasSum` matching `ProbabilityTheory.twoSidedErgodicPosProb`. -/
theorem hasSum_twoSidedStationaryDist_pos (hlamPos : 0 ≤ lamPos) (hmuPos : 0 < muPos)
    (hlamNeg : 0 < lamNeg) (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    HasSum (fun k : ℕ ↦ twoSidedStationaryDist lamPos muPos lamNeg muNeg ((k : ℤ) + 1))
      (twoSidedErgodicPosProb lamPos muPos lamNeg muNeg) := by
  have h := (hasSum_twoSidedStationaryWeight_pos (lamNeg := lamNeg) (muNeg := muNeg)
    hlamPos hmuPos hr.1).div_const (twoSidedStationaryNormConst lamPos muPos lamNeg muNeg)
  rwa [twoSidedStationaryNormConst_apply, ← mul_one_div lamNeg (muPos - lamPos),
    ← mm1MeanBusyPeriod_of_lt (sub_neg.mp hr.1), mul_div_mul_left _ _ hlamNeg.ne',
    ← twoSidedErgodicPosProb_apply] at h

/-- Positive-half-line stationary mass equals `ProbabilityTheory.twoSidedErgodicPosProb`. -/
theorem tsum_twoSidedStationaryDist_pos_eq_ergodicPosProb (hlamPos : 0 ≤ lamPos)
    (hmuPos : 0 < muPos) (hlamNeg : 0 < lamNeg)
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    (∑' k : ℕ, twoSidedStationaryDist lamPos muPos lamNeg muNeg ((k : ℤ) + 1)) =
      twoSidedErgodicPosProb lamPos muPos lamNeg muNeg :=
  (hasSum_twoSidedStationaryDist_pos hlamPos hmuPos hlamNeg hr).tsum_eq

/-- Non-positive-half-line `HasSum` matching
$1 - \pi^{\mathrm{erg}}(\lambda^+, \mu^+, \lambda^-, \mu^-)$. -/
theorem hasSum_twoSidedStationaryDist_nonpos (hlamNeg : 0 < lamNeg) (hmuNeg : 0 ≤ muNeg)
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    HasSum (fun k : ℕ ↦ twoSidedStationaryDist lamPos muPos lamNeg muNeg (-(k : ℤ)))
      (1 - twoSidedErgodicPosProb lamPos muPos lamNeg muNeg) := by
  have h := (hasSum_twoSidedStationaryWeight_nonpos (lamPos := lamPos) (muPos := muPos)
    hlamNeg hmuNeg hr.2).div_const (twoSidedStationaryNormConst lamPos muPos lamNeg muNeg)
  rwa [twoSidedStationaryNormConst_apply, ← mul_one_div lamNeg (lamNeg - muNeg),
    ← mm1MeanBusyPeriod_of_lt (sub_pos.mp hr.2), mul_div_mul_left _ _ hlamNeg.ne',
    ← one_sub_twoSidedErgodicPosProb_eq_busyPeriod_div hr] at h

/-- Non-positive-half-line stationary mass equals
$1 - \pi^{\mathrm{erg}}(\lambda^+, \mu^+, \lambda^-, \mu^-)$. -/
theorem tsum_twoSidedStationaryDist_nonpos_eq_one_sub (hlamNeg : 0 < lamNeg) (hmuNeg : 0 ≤ muNeg)
    (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg) :
    (∑' k : ℕ, twoSidedStationaryDist lamPos muPos lamNeg muNeg (-(k : ℤ))) =
      1 - twoSidedErgodicPosProb lamPos muPos lamNeg muNeg :=
  (hasSum_twoSidedStationaryDist_nonpos hlamNeg hmuNeg hr).tsum_eq

/-- Any detailed-balance solution $\nu' : \mathbb{Z} \to \mathbb{R}$ under $\mu^+ > 0$ and
$\lambda^- > 0$ is a scalar multiple of `ProbabilityTheory.twoSidedStationaryWeight`. -/
theorem eq_mul_twoSidedStationaryWeight_of_detailed_balance (hmuPos : 0 < muPos)
    (hlamNeg : 0 < lamNeg) {ν' : ℤ → ℝ}
    (hdb : ∀ m : ℤ, ν' m * twoSidedBirthRate lamPos lamNeg m =
      ν' (m + 1) * twoSidedDeathRate muPos muNeg (m + 1)) (m : ℤ) :
    ν' m = ν' 0 * twoSidedStationaryWeight lamPos muPos lamNeg muNeg m := by
  have hpos_ind : ∀ k : ℕ, ν' ((k : ℤ) + 1) =
      ν' 0 * twoSidedStationaryWeight lamPos muPos lamNeg muNeg ((k : ℤ) + 1) := by
    intro k; induction k with
    | zero =>
      have h0 := hdb 0
      rw [twoSidedBirthRate_of_nonpos _ _ le_rfl, twoSidedDeathRate_of_pos _ _ (by omega),
        zero_add] at h0
      rw [Nat.cast_zero, zero_add, twoSidedStationaryWeight_one,
        eq_div_of_mul_eq hmuPos.ne' h0.symm, mul_div_assoc]
    | succ k ih =>
      have hstep := hdb ((k : ℤ) + 1)
      rw [twoSidedBirthRate_of_pos _ _ (by omega), twoSidedDeathRate_of_pos _ _ (by omega)] at hstep
      have hcast : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 1 + 1 := by omega
      rw [hcast, eq_div_of_mul_eq hmuPos.ne' hstep.symm, ih, ← hcast,
        twoSidedStationaryWeight_natCast_succ, twoSidedStationaryWeight_natCast_succ, pow_succ]
      field_simp [hmuPos.ne']
  have hnonpos_ind : ∀ k : ℕ, ν' (-(k : ℤ)) =
      ν' 0 * twoSidedStationaryWeight lamPos muPos lamNeg muNeg (-(k : ℤ)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hdb (-((k + 1 : ℕ) : ℤ))
      rw [twoSidedBirthRate_of_nonpos _ _ (by omega), show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by
        omega, twoSidedDeathRate_of_nonpos _ _ (by omega)] at hstep
      rw [eq_div_of_mul_eq hlamNeg.ne' hstep, ih, twoSidedStationaryWeight_neg_natCast,
        twoSidedStationaryWeight_neg_natCast, pow_succ]
      field_simp [hlamNeg.ne']
  by_cases hm : 0 < m
  · rw [show m = ((m - 1).toNat : ℤ) + 1 by omega]; exact hpos_ind (m - 1).toNat
  · rw [show m = -((-m).toNat : ℤ) by omega]; exact hnonpos_ind (-m).toNat

section ErgodicStationary

variable (hlamPos : 0 ≤ lamPos) (hmuPos : 0 < muPos) (hlamNeg : 0 < lamNeg) (hmuNeg : 0 ≤ muNeg)
  (hr : IsTwoSidedErgodic lamPos muPos lamNeg muNeg)

include hlamPos hmuPos hlamNeg hmuNeg hr

/-- Nonnegativity of `ProbabilityTheory.twoSidedStationaryDist` in the ergodic regime. -/
theorem twoSidedStationaryDist_nonneg (m : ℤ) :
    0 ≤ twoSidedStationaryDist lamPos muPos lamNeg muNeg m :=
  div_nonneg (twoSidedStationaryWeight_nonneg hlamPos hmuPos hlamNeg hmuNeg m)
    (twoSidedStationaryNormConst_pos hlamNeg hr).le

/-- Full `HasSum` over $\mathbb{Z}$ for `ProbabilityTheory.twoSidedStationaryWeight`. -/
theorem hasSum_twoSidedStationaryWeight :
    HasSum (twoSidedStationaryWeight lamPos muPos lamNeg muNeg)
      (twoSidedStationaryNormConst lamPos muPos lamNeg muNeg) := by
  have hpos := hasSum_twoSidedStationaryWeight_pos (lamNeg := lamNeg) (muNeg := muNeg)
    hlamPos hmuPos hr.1
  have hnonpos := hasSum_twoSidedStationaryWeight_nonpos (lamPos := lamPos) (muPos := muPos)
    hlamNeg hmuNeg hr.2
  have hneg : HasSum (fun m : ℤ ↦ twoSidedStationaryWeight lamPos muPos lamNeg muNeg (-m))
      (lamNeg / (lamNeg - muNeg) + lamNeg / (muPos - lamPos)) :=
    HasSum.of_nat_of_neg_add_one hnonpos (by simpa only [neg_neg] using hpos)
  rw [add_comm, ← twoSidedStationaryNormConst_eq_add hr] at hneg
  exact (Equiv.neg ℤ).hasSum_iff.mp hneg

/-- Summability of `ProbabilityTheory.twoSidedStationaryWeight` over $\mathbb{Z}$. -/
theorem summable_twoSidedStationaryWeight :
    Summable (twoSidedStationaryWeight lamPos muPos lamNeg muNeg) :=
  (hasSum_twoSidedStationaryWeight hlamPos hmuPos hlamNeg hmuNeg hr).summable

/-- Total sum of `ProbabilityTheory.twoSidedStationaryWeight` over $\mathbb{Z}$. -/
theorem tsum_twoSidedStationaryWeight :
    (∑' m : ℤ, twoSidedStationaryWeight lamPos muPos lamNeg muNeg m) =
      twoSidedStationaryNormConst lamPos muPos lamNeg muNeg :=
  (hasSum_twoSidedStationaryWeight hlamPos hmuPos hlamNeg hmuNeg hr).tsum_eq

/-- Normalized stationary weights `ProbabilityTheory.twoSidedStationaryDist` sum to $1$. -/
theorem hasSum_twoSidedStationaryDist :
    HasSum (twoSidedStationaryDist lamPos muPos lamNeg muNeg) 1 := by
  have h := (hasSum_twoSidedStationaryWeight hlamPos hmuPos hlamNeg hmuNeg hr).div_const
    (twoSidedStationaryNormConst lamPos muPos lamNeg muNeg)
  rwa [div_self (twoSidedStationaryNormConst_pos hlamNeg hr).ne'] at h

/-- Summability of `ProbabilityTheory.twoSidedStationaryDist` over $\mathbb{Z}$. -/
theorem summable_twoSidedStationaryDist :
    Summable (twoSidedStationaryDist lamPos muPos lamNeg muNeg) :=
  (hasSum_twoSidedStationaryDist hlamPos hmuPos hlamNeg hmuNeg hr).summable

/-- Total probability mass of `ProbabilityTheory.twoSidedStationaryDist` over $\mathbb{Z}$ is $1$.
-/
theorem tsum_twoSidedStationaryDist_eq_one :
    (∑' m : ℤ, twoSidedStationaryDist lamPos muPos lamNeg muNeg m) = 1 :=
  (hasSum_twoSidedStationaryDist hlamPos hmuPos hlamNeg hmuNeg hr).tsum_eq

/-- Uniqueness of `ProbabilityTheory.twoSidedStationaryDist` among `HasSum ν' 1` solutions of
detailed balance. -/
theorem eq_twoSidedStationaryDist_of_hasSum_detailed_balance {ν' : ℤ → ℝ} (hsum : HasSum ν' 1)
    (hdb : ∀ m : ℤ, ν' m * twoSidedBirthRate lamPos lamNeg m =
      ν' (m + 1) * twoSidedDeathRate muPos muNeg (m + 1)) :
    ν' = twoSidedStationaryDist lamPos muPos lamNeg muNeg := by
  have hscale := eq_mul_twoSidedStationaryWeight_of_detailed_balance hmuPos hlamNeg hdb
  have hsum_eq : HasSum ν' (ν' 0 * twoSidedStationaryNormConst lamPos muPos lamNeg muNeg) :=
    ((hasSum_twoSidedStationaryWeight hlamPos hmuPos hlamNeg hmuNeg hr).mul_left (ν' 0)).congr_fun
      fun m ↦ hscale m
  have hν0 := eq_div_of_mul_eq (twoSidedStationaryNormConst_pos hlamNeg hr).ne'
    (hsum_eq.unique hsum)
  ext m; rw [hscale m, hν0, twoSidedStationaryDist_apply, one_div, inv_mul_eq_div]

/-- Uniqueness of `ProbabilityTheory.twoSidedStationaryDist` via `Summable ν'` and
`∑' m, ν' m = 1`. -/
theorem eq_twoSidedStationaryDist_of_summable_detailed_balance {ν' : ℤ → ℝ}
    (hsumm : Summable ν') (htsum : (∑' m : ℤ, ν' m) = 1)
    (hdb : ∀ m : ℤ, ν' m * twoSidedBirthRate lamPos lamNeg m =
      ν' (m + 1) * twoSidedDeathRate muPos muNeg (m + 1)) :
    ν' = twoSidedStationaryDist lamPos muPos lamNeg muNeg :=
  eq_twoSidedStationaryDist_of_hasSum_detailed_balance hlamPos hmuPos hlamNeg hmuNeg hr
    (htsum ▸ hsumm.hasSum) hdb

end ErgodicStationary

end StationaryProperties

/-- Symmetric ergodic witness with rates $(1, 2, 2, 1)$: $\pi = 1/2$, $Z = 4$,
$\nu(0) = \nu(1) = 1/4$, and total mass $1$. -/
theorem twoSidedStationaryDist_symmetric_witness :
    IsTwoSidedErgodic 1 2 2 1 ∧ twoSidedErgodicPosProb 1 2 2 1 = 1 / 2 ∧
      twoSidedStationaryNormConst 1 2 2 1 = 4 ∧ twoSidedStationaryDist 1 2 2 1 0 = 1 / 4 ∧
      twoSidedStationaryDist 1 2 2 1 1 = 1 / 4 ∧
      (∑' m : ℤ, twoSidedStationaryDist 1 2 2 1 m) = 1 := by
  have hr : IsTwoSidedErgodic 1 2 2 1 := by norm_num
  have hZ : twoSidedStationaryNormConst 1 2 2 1 = 4 := by
    rw [twoSidedStationaryNormConst_eq_add hr]; norm_num
  exact ⟨hr, by rw [twoSidedErgodicPosProb_eq_div hr]; norm_num, hZ,
    by rw [twoSidedStationaryDist_zero, hZ],
    by rw [twoSidedStationaryDist_apply, twoSidedStationaryWeight_one, hZ]; norm_num,
    tsum_twoSidedStationaryDist_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr⟩

/-- Sharpness counterexample: in the non-ergodic regime $(2, 1, 2, 1)$,
`ProbabilityTheory.twoSidedStationaryWeight` is not summable over $\mathbb{Z}$. -/
theorem not_summable_twoSidedStationaryWeight_witness :
    ¬ IsTwoSidedErgodic 2 1 2 1 ∧ ¬ Summable (twoSidedStationaryWeight 2 1 2 1) := by
  refine ⟨by norm_num, fun hs ↦ ?_⟩
  have ht0 := (hs.comp_injective fun a b hab ↦ by omega :
    Summable fun k : ℕ ↦ twoSidedStationaryWeight 2 1 2 1 ((k : ℤ) + 1)).tendsto_atTop_zero
  have hge : ∀ k : ℕ, (2 : ℝ) ≤ twoSidedStationaryWeight 2 1 2 1 ((k : ℤ) + 1) := fun k ↦ by
    rw [twoSidedStationaryWeight_natCast_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2 / 1) (n := k)]
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds ht0 hge]

end TwoSidedStationary

/-! ## Section 3: Fluid-scaled $L^2$ vanishing -/

section FluidL2Vanishing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Unconditional Bochner scaling identity:
$\int (M(\omega) / n)^2\,\mathrm{d}\mu = (\int M(\omega)^2\,\mathrm{d}\mu) / n^2$. -/
theorem integral_sq_div_natCast_eq (M : Ω → ℝ) (n : ℕ) :
    (∫ ω, (M ω / (n : ℝ)) ^ 2 ∂μ) = (∫ ω, (M ω) ^ 2 ∂μ) / (n : ℝ) ^ 2 := by
  have hfn : (fun ω ↦ (M ω / (n : ℝ)) ^ 2) = fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * (M ω) ^ 2 := by
    ext ω; rw [div_pow, div_eq_inv_mul]
  rw [hfn, integral_const_mul, inv_mul_eq_div]

/-- Quantitative fluid-scaled $L^2$ bound: if $1 \le n$ and
$\int M(\omega)^2\,\mathrm{d}\mu \le C n$, then $\int (M(\omega) / n)^2\,\mathrm{d}\mu \le C / n$.
-/
theorem integral_sq_div_natCast_le {M : Ω → ℝ} {C : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hbound : (∫ ω, (M ω) ^ 2 ∂μ) ≤ C * (n : ℝ)) :
    (∫ ω, (M ω / (n : ℝ)) ^ 2 ∂μ) ≤ C / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [integral_sq_div_natCast_eq]
  calc (∫ ω, (M ω) ^ 2 ∂μ) / (n : ℝ) ^ 2
      ≤ (C * (n : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hbound (sq_nonneg _)
    _ = C / (n : ℝ) := by field_simp [hn_pos.ne']

/-- General $o(n^2)$ fluid-scaled $L^2$ vanishing: if $(\int M_n^2\,\mathrm{d}\mu) / n^2 \to 0$,
then $\int (M_n / n)^2\,\mathrm{d}\mu \to 0$. -/
theorem tendsto_integral_sq_div_natCast_zero_of_div_sq {M : ℕ → Ω → ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∫ ω, (M n ω) ^ 2 ∂μ) / (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (M n ω / (n : ℝ)) ^ 2 ∂μ) atTop (𝓝 0) :=
  h.congr fun n ↦ (integral_sq_div_natCast_eq (M n) n).symm

/-- Linear-variance fluid-scaled $L^2$ vanishing: if $\int M_n^2\,\mathrm{d}\mu \le C n$
eventually, then $\int (M_n / n)^2\,\mathrm{d}\mu \to 0$. -/
theorem tendsto_integral_sq_div_natCast_zero {M : ℕ → Ω → ℝ} {C : ℝ}
    (hbound : ∀ᶠ n : ℕ in atTop, (∫ ω, (M n ω) ^ 2 ∂μ) ≤ C * (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (M n ω / (n : ℝ)) ^ 2 ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0))
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with n hbn hn
  exact integral_sq_div_natCast_le hn hbn

/-- Quantitative Markov/Chebyshev tail bound in $[0, \infty]$ under explicit square-integrability
of $M / n$. -/
theorem measure_abs_div_natCast_ge_le {M : Ω → ℝ} {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hint : Integrable (fun ω ↦ (M ω / (n : ℝ)) ^ 2) μ) :
    μ {ω | ε ≤ |M ω / (n : ℝ)|} ≤
      ENNReal.ofReal (∫ ω, (M ω / (n : ℝ)) ^ 2 ∂μ) / ENNReal.ofReal (ε ^ 2) := by
  have hae := hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hset : {ω | ε ≤ |M ω / (n : ℝ)|} =
      {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((M ω / (n : ℝ)) ^ 2)} := by
    ext ω; simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    refine ⟨fun h ↦ by simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self hε.le h, fun h ↦ ?_⟩
    have hsq : |M ω / (n : ℝ)| ^ 2 = (M ω / (n : ℝ)) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (M ω / (n : ℝ))]
  have hmarkov := mul_meas_ge_le_lintegral₀ hae (ENNReal.ofReal (ε ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hmarkov
  rw [hset, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmarkov

/-- Chebyshev convergence in probability from fluid-scaled $L^2$ vanishing and integrability. -/
theorem tendsto_measure_abs_div_natCast_ge_zero {M : ℕ → Ω → ℝ}
    (hL2 : Tendsto (fun n : ℕ ↦ ∫ ω, (M n ω / (n : ℝ)) ^ 2 ∂μ) atTop (𝓝 0))
    (hint : ∀ n : ℕ, Integrable (fun ω ↦ (M n ω / (n : ℝ)) ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ {ω | ε ≤ |M n ω / (n : ℝ)|}) atTop (𝓝 0) := by
  have hε2_ne : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ ω, (M n ω / (n : ℝ)) ^ 2 ∂μ))
      atTop (𝓝 (ENNReal.ofReal 0)) := (ENNReal.continuous_ofReal.tendsto 0).comp hL2
  rw [ENNReal.ofReal_zero] at hof
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const hof (Or.inr hε2_ne))
    (fun _ ↦ zero_le) (fun n ↦ measure_abs_div_natCast_ge_le hε (hint n))

/-- Sharpness witness against dropping `Integrable`: on $(\mathbb{R}, \mathrm{volume})$,
$M_n(\omega) = n$ has totalized Bochner integral $0$, yet
$\mathrm{volume}\{\omega : 1/2 \le |M_n(\omega) / n|\} = \infty$. -/
theorem exists_nonintegrable_integral_sq_zero_measure_top :
    ∃ M : ℕ → ℝ → ℝ,
      Tendsto (fun n : ℕ ↦ ∫ ω : ℝ, (M n ω / (n : ℝ)) ^ 2 ∂volume) atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → volume {ω : ℝ | (1 / 2 : ℝ) ≤ |M n ω / (n : ℝ)|} = ⊤ := by
  refine ⟨fun n _ ↦ (n : ℝ), ?_, fun n hn ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [div_self (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0), one_pow, integral_const,
      Measure.real, Real.volume_univ, ENNReal.toReal_top, zero_smul]
  · have hset : {ω : ℝ | (1 / 2 : ℝ) ≤ |(n : ℝ) / (n : ℝ)|} = Set.univ := by
      ext ω; simp [div_self (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]; norm_num
    rw [hset, Real.volume_univ]

end FluidL2Vanishing

/-! ## Section 4: Stochastic occupation-integral averaging on `[t₁, t₂]` -/

section OccupationIntegralAveraging

private lemma intervalIntegrable_mono_Icc {f : ℝ → ℝ} {t₁ t₂ a b : ℝ}
    (hf : IntervalIntegrable f volume t₁ t₂) (ha : t₁ ≤ a) (hab : a ≤ b) (hb : b ≤ t₂) :
    IntervalIntegrable f volume a b := by
  refine hf.mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
  exact Set.Icc_subset_Icc ha hb

private noncomputable def unifPart (t₁ t₂ : ℝ) (K j : ℕ) : ℝ :=
  t₁ + (j : ℝ) * ((t₂ - t₁) / (K : ℝ))

private lemma unifPart_end {t₁ t₂ : ℝ} {K : ℕ} (hK : 1 ≤ K) : unifPart t₁ t₂ K K = t₂ := by
  simp only [unifPart, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (K : ℝ) ≠ 0)]; ring

private lemma unifPart_step (t₁ t₂ : ℝ) (K j : ℕ) :
    unifPart t₁ t₂ K (j + 1) - unifPart t₁ t₂ K j = (t₂ - t₁) / (K : ℝ) := by
  simp only [unifPart]; push_cast; ring

private lemma unifPart_bounds {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {K j : ℕ} (hK : 1 ≤ K) (hj : j < K) :
    t₁ ≤ unifPart t₁ t₂ K j ∧ unifPart t₁ t₂ K j ≤ unifPart t₁ t₂ K (j + 1) ∧
      unifPart t₁ t₂ K (j + 1) ≤ t₂ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hnn : 0 ≤ (t₂ - t₁) / (K : ℝ) := div_nonneg (sub_nonneg.mpr ht) hK_pos.le
  refine ⟨by simp only [unifPart]; linarith [mul_nonneg (Nat.cast_nonneg j) hnn],
    by linarith [unifPart_step t₁ t₂ K j], ?_⟩
  simp only [unifPart]
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ)) hnn
  rw [mul_div_cancel₀ _ hK_pos.ne'] at hmul; linarith

/-- Subinterval occupation convergence on every $[a, b] \subseteq [t_1, t_2]$. -/
theorem tendsto_intervalIntegral_subinterval_of_occupation {t₁ t₂ : ℝ}
    {I : ℕ → ℝ → ℝ} {π : ℝ → ℝ}
    (hI_int : ∀ n, IntervalIntegrable (I n) volume t₁ t₂)
    (hπ_int : IntervalIntegrable π volume t₁ t₂)
    (hocc : ∀ t ∈ Set.Icc t₁ t₂,
      Tendsto (fun n ↦ ∫ s in t₁..t, I n s) atTop (𝓝 (∫ s in t₁..t, π s)))
    {a b : ℝ} (ha : t₁ ≤ a) (hab : a ≤ b) (hb : b ≤ t₂) :
    Tendsto (fun n ↦ ∫ s in a..b, I n s) atTop (𝓝 (∫ s in a..b, π s)) := by
  have hsub := (hocc b ⟨ha.trans hab, hb⟩).sub (hocc a ⟨ha, hab.trans hb⟩)
  have hπ_eq : (∫ s in t₁..b, π s) - (∫ s in t₁..a, π s) = ∫ s in a..b, π s := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hπ_int le_rfl ha (hab.trans hb))
      (intervalIntegrable_mono_Icc hπ_int ha hab hb)]
  rw [hπ_eq] at hsub
  refine hsub.congr fun n ↦ by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc (hI_int n) le_rfl ha (hab.trans hb))
      (intervalIntegrable_mono_Icc (hI_int n) ha hab hb)]

private lemma abs_intervalIntegral_mul_sub_step_sum_le {t₁ t₂ η : ℝ} (ht : t₁ < t₂)
    {f g : ℝ → ℝ} (hf_bdd : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ f s ∧ f s ≤ 1)
    (hf_int : IntervalIntegrable f volume t₁ t₂) (hg_cont : ContinuousOn g (Set.Icc t₁ t₂))
    {K : ℕ} (hK : 1 ≤ K)
    (hosc : ∀ j < K, ∀ s ∈ Set.Icc (unifPart t₁ t₂ K j) (unifPart t₁ t₂ K (j + 1)),
      |g s - g (unifPart t₁ t₂ K j)| ≤ η) :
    |(∫ s in t₁..t₂, f s * g s) - ∑ j ∈ Finset.range K,
        (∫ s in unifPart t₁ t₂ K j..unifPart t₁ t₂ K (j + 1), f s) *
          g (unifPart t₁ t₂ K j)| ≤ η * (t₂ - t₁) := by
  set p := unifPart t₁ t₂ K
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfg_int := hf_int.mul_continuousOn (by rwa [Set.uIcc_of_le ht.le])
  have hsplit : (∫ s in t₁..t₂, f s * g s) =
      ∑ j ∈ Finset.range K, ∫ s in p j..p (j + 1), f s * g s := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := K)
      (f := fun s ↦ f s * g s) fun j hj ↦ by
        obtain ⟨hlo, hle, hhi⟩ := unifPart_bounds ht.le hK hj
        exact intervalIntegrable_mono_Icc hfg_int hlo hle hhi
    rw [show p 0 = t₁ by simp [p, unifPart], show p K = t₂ from unifPart_end hK] at hsum
    exact hsum.symm
  have hdiff : (∫ s in t₁..t₂, f s * g s) -
      ∑ j ∈ Finset.range K, (∫ s in p j..p (j + 1), f s) * g (p j) =
      ∑ j ∈ Finset.range K, ∫ s in p j..p (j + 1), f s * (g s - g (p j)) := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hlo, hle, hhi⟩ := unifPart_bounds ht.le hK (Finset.mem_range.mp hj)
    rw [← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (intervalIntegrable_mono_Icc hfg_int hlo hle hhi)
        ((intervalIntegrable_mono_Icc hf_int hlo hle hhi).mul_const _)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hdiff]
  calc |∑ j ∈ Finset.range K, ∫ s in p j..p (j + 1), f s * (g s - g (p j))|
      ≤ ∑ j ∈ Finset.range K, |∫ s in p j..p (j + 1), f s * (g s - g (p j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range K, η * ((t₂ - t₁) / (K : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjlt : j < K := Finset.mem_range.mp hj
        obtain ⟨hlo, hle, hhi⟩ := unifPart_bounds ht.le hK hjlt
        have hstep := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
          (f := fun s ↦ f s * (g s - g (p j))) (a := p j) (b := p (j + 1)) fun s hs ↦ by
          rw [Set.uIoc_of_le hle] at hs
          have hf_s := hf_bdd s ⟨hlo.trans hs.1.le, hs.2.trans hhi⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_s.1]
          simpa using mul_le_mul hf_s.2 (hosc j hjlt s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) zero_le_one
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), unifPart_step] at hstep
    _ = η * (t₂ - t₁) := by simp; field_simp [hK_pos.ne']

section OccupationTheorems

variable {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {I : ℕ → ℝ → ℝ} {π g : ℝ → ℝ}
  (hI_bounds : ∀ n, ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ I n s ∧ I n s ≤ 1)
  (hI_int : ∀ n, IntervalIntegrable (I n) volume t₁ t₂)
  (hπ_bounds : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ π s ∧ π s ≤ 1)
  (hπ_int : IntervalIntegrable π volume t₁ t₂)
  (hocc : ∀ t ∈ Set.Icc t₁ t₂,
    Tendsto (fun n ↦ ∫ s in t₁..t, I n s) atTop (𝓝 (∫ s in t₁..t, π s)))
  (hg : ContinuousOn g (Set.Icc t₁ t₂))

include ht hI_bounds hI_int hπ_bounds hπ_int hocc hg

/-- Stochastic occupation-integral averaging for a fixed continuous integrand on $[t_1, t_2]$. -/
theorem tendsto_intervalIntegral_mul_continuousOn :
    Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s * g s) atTop (𝓝 (∫ s in t₁..t₂, π s * g s)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · rw [Metric.tendsto_atTop]; intro ε hε
    have hL_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    set η : ℝ := ε / (3 * (t₂ - t₁))
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg)) η (div_pos hε (by positivity))
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((t₂ - t₁) / δ)
    set K : ℕ := max 1 K₀
    have hK_ge : 1 ≤ K := le_max_left 1 K₀
    have hmesh : (t₂ - t₁) / (K : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hK_ge)).mpr
      (((div_lt_iff₀ hδ_pos).mp (hK₀.trans_le (Nat.cast_le.mpr (le_max_right 1 K₀)))).trans_eq
        (mul_comm _ _))
    set p := unifPart t₁ t₂ K
    have hosc : ∀ j < K, ∀ s ∈ Set.Icc (p j) (p (j + 1)), |g s - g (p j)| ≤ η := by
      intro j hj s hs
      obtain ⟨hlo, hle, hhi⟩ := unifPart_bounds hlt.le hK_ge hj
      have hdist : dist s (p j) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, unifPart_step t₁ t₂ K j]
      have hres := hδ s ⟨hlo.trans hs.1, hs.2.trans hhi⟩ (p j) ⟨hlo, hle.trans hhi⟩ hdist
      rw [Real.dist_eq] at hres; exact hres.le
    have hsum_lim : Tendsto (fun n ↦
        ∑ j ∈ Finset.range K, (∫ s in p j..p (j + 1), I n s) * g (p j)) atTop
        (𝓝 (∑ j ∈ Finset.range K, (∫ s in p j..p (j + 1), π s) * g (p j))) :=
      tendsto_finsetSum _ fun j hj ↦ by
        obtain ⟨hlo, hle, hhi⟩ := unifPart_bounds hlt.le hK_ge (Finset.mem_range.mp hj)
        exact (tendsto_intervalIntegral_subinterval_of_occupation hI_int hπ_int hocc hlo hle hhi)
          |>.mul_const (g (p j))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_lim) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hηL : η * (t₂ - t₁) = ε / 3 := by simp only [η]; field_simp [hL_pos.ne']
    have h1 := abs_intervalIntegral_mul_sub_step_sum_le hlt (hI_bounds n) (hI_int n) hg hK_ge hosc
    have h2 := abs_intervalIntegral_mul_sub_step_sum_le hlt hπ_bounds hπ_int hg hK_ge hosc
    rw [hηL] at h1 h2
    set S_I := ∑ j ∈ Finset.range K, (∫ s in p j..p (j + 1), I n s) * g (p j)
    set S_π := ∑ j ∈ Finset.range K, (∫ s in p j..p (j + 1), π s) * g (p j)
    have h3 : |S_I - S_π| < ε / 3 := by simpa [Real.dist_eq] using hN n hn
    rw [Real.dist_eq]
    have hadd := abs_add_le ((∫ s in t₁..t₂, I n s * g s) - S_I) (S_I - S_π)
    have hsub := abs_sub (((∫ s in t₁..t₂, I n s * g s) - S_I) + (S_I - S_π))
      ((∫ s in t₁..t₂, π s * g s) - S_π)
    rw [show ((∫ s in t₁..t₂, I n s * g s) - S_I) + (S_I - S_π) -
        ((∫ s in t₁..t₂, π s * g s) - S_π) =
        (∫ s in t₁..t₂, I n s * g s) - (∫ s in t₁..t₂, π s * g s) by ring] at hsub
    linarith

/-- Stochastic occupation-integral averaging for a uniformly convergent sequence of integrands
`g_seq n → g` on $[t_1, t_2]$. -/
theorem tendsto_intervalIntegral_mul_of_tendsto_uniform {g_seq : ℕ → ℝ → ℝ}
    (hIg_int : ∀ n, IntervalIntegrable (fun s ↦ I n s * g_seq n s) volume t₁ t₂)
    (hgunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Set.Icc t₁ t₂, |g_seq n s - g s| ≤ ε) :
    Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s * g_seq n s) atTop (𝓝 (∫ s in t₁..t₂, π s * g s)) := by
  have hfixed := tendsto_intervalIntegral_mul_continuousOn ht hI_bounds hI_int hπ_bounds hπ_int
    hocc hg
  rw [Metric.tendsto_atTop] at hfixed ⊢; intro ε hε
  have hden_pos : 0 < t₂ - t₁ + 1 := by linarith
  set δ : ℝ := ε / (2 * (t₂ - t₁ + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hgunif δ hδ_pos)
  obtain ⟨N₂, hN₂⟩ := hfixed (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  have hsub_eq : (∫ s in t₁..t₂, I n s * g_seq n s) - (∫ s in t₁..t₂, I n s * g s) =
      ∫ s in t₁..t₂, I n s * (g_seq n s - g s) := by
    rw [← intervalIntegral.integral_sub (hIg_int n)
      ((hI_int n).mul_continuousOn (by rwa [Set.uIcc_of_le ht]))]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hdiff : |(∫ s in t₁..t₂, I n s * g_seq n s) - (∫ s in t₁..t₂, I n s * g s)| ≤
      δ * (t₂ - t₁) := by
    rw [hsub_eq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ)
      (f := fun s ↦ I n s * (g_seq n s - g s)) (a := t₁) (b := t₂) fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs
      have hIs := hI_bounds n s ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hIs.1]
      simpa using mul_le_mul hIs.2 (h1 s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) zero_le_one
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hnorm
  have hδ_lt : δ * (t₂ - t₁) < ε / 2 := by
    calc δ * (t₂ - t₁) < δ * (t₂ - t₁ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
      _ = ε / 2 := by simp only [δ]; field_simp [hden_pos.ne']
  rw [Real.dist_eq] at h2 ⊢
  have hadd := abs_add_le ((∫ s in t₁..t₂, I n s * g_seq n s) - (∫ s in t₁..t₂, I n s * g s))
    ((∫ s in t₁..t₂, I n s * g s) - (∫ s in t₁..t₂, π s * g s))
  rw [show ((∫ s in t₁..t₂, I n s * g_seq n s) - (∫ s in t₁..t₂, I n s * g s)) +
      ((∫ s in t₁..t₂, I n s * g s) - (∫ s in t₁..t₂, π s * g s)) =
      (∫ s in t₁..t₂, I n s * g_seq n s) - (∫ s in t₁..t₂, π s * g s) by ring] at hadd
  linarith

/-- Corollary of `ProbabilityTheory.tendsto_intervalIntegral_mul_of_tendsto_uniform` when each
`g_seq n` is continuous on $[t_1, t_2]$, automatically discharging `IntervalIntegrable`. -/
theorem tendsto_intervalIntegral_mul_of_continuousOn_tendsto_uniform {g_seq : ℕ → ℝ → ℝ}
    (hg_seq_cont : ∀ n, ContinuousOn (g_seq n) (Set.Icc t₁ t₂))
    (hgunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Set.Icc t₁ t₂, |g_seq n s - g s| ≤ ε) :
    Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s * g_seq n s) atTop (𝓝 (∫ s in t₁..t₂, π s * g s)) :=
  tendsto_intervalIntegral_mul_of_tendsto_uniform ht hI_bounds hI_int hπ_bounds hπ_int hocc hg
    (fun n ↦ (hI_int n).mul_continuousOn (by rw [Set.uIcc_of_le ht]; exact hg_seq_cont n)) hgunif

end OccupationTheorems

/-- Constant-integrand corollary:
$\int_{t_1}^{t_2} I_n(s)\,c\,\mathrm{d}s \to (\int_{t_1}^{t_2} \pi(s)\,\mathrm{d}s)\,c$. -/
theorem tendsto_intervalIntegral_mul_const {t₁ t₂ : ℝ} {I : ℕ → ℝ → ℝ} {π : ℝ → ℝ} (c : ℝ)
    (hocc : Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s) atTop (𝓝 (∫ s in t₁..t₂, π s))) :
    Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s * c) atTop (𝓝 ((∫ s in t₁..t₂, π s) * c)) := by
  simpa only [intervalIntegral.integral_mul_const] using hocc.mul_const c

/-- Constant-limit specialization: if the limit occupation density is a constant
$\pi_0 \in [0, 1]$, then $\int_{t_1}^{t_2} I_n(s)\,g(s)\,\mathrm{d}s \to
\pi_0 \int_{t_1}^{t_2} g(s)\,\mathrm{d}s$. -/
theorem tendsto_intervalIntegral_mul_continuousOn_const_limit {t₁ t₂ π₀ : ℝ} (ht : t₁ ≤ t₂)
    (hπ₀ : 0 ≤ π₀ ∧ π₀ ≤ 1) {I : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hI_bounds : ∀ n, ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ I n s ∧ I n s ≤ 1)
    (hI_int : ∀ n, IntervalIntegrable (I n) volume t₁ t₂)
    (hocc : ∀ t ∈ Set.Icc t₁ t₂,
      Tendsto (fun n ↦ ∫ s in t₁..t, I n s) atTop (𝓝 ((t - t₁) * π₀)))
    (hg : ContinuousOn g (Set.Icc t₁ t₂)) :
    Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s * g s) atTop (𝓝 (π₀ * ∫ s in t₁..t₂, g s)) := by
  have hπ_occ : ∀ t ∈ Set.Icc t₁ t₂,
      Tendsto (fun n ↦ ∫ s in t₁..t, I n s) atTop (𝓝 (∫ _s in t₁..t, π₀)) := fun t ht_mem ↦ by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hocc t ht_mem
  simpa [intervalIntegral.integral_const_mul] using
    tendsto_intervalIntegral_mul_continuousOn ht hI_bounds hI_int (fun _ _ ↦ hπ₀)
      intervalIntegrable_const hπ_occ hg

/-- Constant-limit and constant-integrand specialization:
$\int_{t_1}^{t_2} I_n(s)\,c\,\mathrm{d}s \to (t_2 - t_1)\,\pi_0\,c$. -/
theorem tendsto_intervalIntegral_mul_const_of_const_limit {t₁ t₂ π₀ : ℝ} {I : ℕ → ℝ → ℝ} (c : ℝ)
    (hocc : Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s) atTop (𝓝 ((t₂ - t₁) * π₀))) :
    Tendsto (fun n ↦ ∫ s in t₁..t₂, I n s * c) atTop (𝓝 ((t₂ - t₁) * π₀ * c)) := by
  simpa only [intervalIntegral.integral_mul_const] using hocc.mul_const c

/-- Oscillatory Riemann--Lebesgue witness on $[0, 1]$: $I_n(s) = (1 + \cos((n + 1)s)) / 2$ averages
every continuous integrand $g$ on $[0, 1]$ to $\frac{1}{2} \int_0^1 g(s)\,\mathrm{d}s$. -/
theorem exists_oscillatory_occupation_averaging_witness :
    ∃ I : ℕ → ℝ → ℝ,
      (∀ n, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ I n s ∧ I n s ≤ 1) ∧
      (∀ n, IntervalIntegrable (I n) volume 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, I n s) atTop (𝓝 ((t - 0) * (1 / 2)))) ∧
      (∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (0 : ℝ) 1) →
        Tendsto (fun n ↦ ∫ s in (0 : ℝ)..1, I n s * g s) atTop
          (𝓝 ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, g s))) := by
  let I : ℕ → ℝ → ℝ := fun n s ↦ (1 + Real.cos (((n + 1 : ℕ) : ℝ) * s)) / 2
  have hbdd : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ I n s ∧ I n s ≤ 1 := fun n s _ ↦ by
    dsimp only [I]
    constructor <;> linarith [Real.neg_one_le_cos (((n + 1 : ℕ) : ℝ) * s),
      Real.cos_le_one (((n + 1 : ℕ) : ℝ) * s)]
  have hint : ∀ n, IntervalIntegrable (I n) volume 0 1 := fun n ↦
    (by dsimp only [I]; fun_prop : Continuous (I n)).intervalIntegrable 0 1
  have hocc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, I n s) atTop (𝓝 ((t - 0) * (1 / 2))) := by
    intro t _
    have heq : ∀ n : ℕ, (∫ s in (0 : ℝ)..t, I n s) =
        t / 2 + Real.sin (((n + 1 : ℕ) : ℝ) * t) / (2 * ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
      have hω : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
          (fun x : ℝ ↦ x / 2 + Real.sin (((n + 1 : ℕ) : ℝ) * x) / (2 * ((n + 1 : ℕ) : ℝ)))
          (I n s) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * x))
            (Real.cos (((n + 1 : ℕ) : ℝ) * s) * (((n + 1 : ℕ) : ℝ) * 1)) s :=
          (Real.hasDerivAt_sin (((n + 1 : ℕ) : ℝ) * s)).comp s
            ((hasDerivAt_id s).const_mul ((n + 1 : ℕ) : ℝ))
        have h3 := h1.add (h2.div_const (2 * ((n + 1 : ℕ) : ℝ)))
        have hval : 1 / 2 + Real.cos (((n + 1 : ℕ) : ℝ) * s) * (((n + 1 : ℕ) : ℝ) * 1) /
            (2 * ((n + 1 : ℕ) : ℝ)) = I n s := by dsimp only [I]; field_simp [hω]
        rwa [hval] at h3
      simpa [zero_div, mul_zero, Real.sin_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        hderiv ((by dsimp only [I]; fun_prop : Continuous (I n)).intervalIntegrable 0 t)
    have hhi : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hlo : Tendsto (fun n : ℕ ↦ -(1 / (2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      simpa only [neg_zero] using hhi.neg
    have hrem : Tendsto (fun n : ℕ ↦
        Real.sin (((n + 1 : ℕ) : ℝ) * t) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [← neg_div]
        exact div_le_div_of_nonneg_right (Real.neg_one_le_sin _) (by positivity)
      · exact div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)
    have hsum : Tendsto (fun n : ℕ ↦
        t / 2 + Real.sin (((n + 1 : ℕ) : ℝ) * t) / (2 * ((n + 1 : ℕ) : ℝ))) atTop
        (𝓝 ((t - 0) * (1 / 2))) := by
      convert (tendsto_const_nhds (x := t / 2)).add hrem using 2; ring
    exact hsum.congr fun n ↦ (heq n).symm
  exact ⟨I, hbdd, hint, hocc, fun g hg ↦
    tendsto_intervalIntegral_mul_continuousOn_const_limit (by norm_num) (by norm_num)
      hbdd hint hocc hg⟩

end OccupationIntegralAveraging

end ProbabilityTheory
