module

public import PaperLib.Analysis.QCalculus.QGamma

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The $q$-Mittag-Leffler Function

Foundational Layer 3 development of the two-parameter $q$-Mittag-Leffler function
$E_{\alpha, \beta}^{(q)}(z) = \sum_{k=0}^\infty \frac{z^k}{\Gamma_q(\alpha k + \beta)}$
for $q \in (0, 1)$, $\alpha > 0$, and $\beta > 0$:

1. **Definitions and basic identities**: `qMittagLefflerTerm`, `qMittagLeffler`, the real
   restriction `qMittagLefflerReal`, the one-parameter specialization `qMittagLefflerOne`,
   zero evaluations (`qMittagLeffler_zero`, `qMittagLefflerReal_zero`,
   `qMittagLefflerOne_zero`), and complex-real compatibility (`qMittagLeffler_ofReal`,
   `qMittagLefflerReal_eq_re`).
2. **Exact radius of convergence $(1 - q)^{-\alpha}$ and sharpness**: the $q$-Gamma ratio
   asymptotics (`tendsto_qGamma_div_succ`, `tendsto_norm_qGamma_div_succ`), absolute and termwise
   summability on the open disk $|z| < (1 - q)^{-\alpha}$ (`summable_norm_qMittagLefflerTerm`,
   `summable_qMittagLefflerTerm`, `summable_abs_qMittagLefflerReal_term`), divergence on the
   complement $|z| \ge (1 - q)^{-\alpha}$ (`not_summable_qMittagLefflerTerm_of_le_norm`), the
   power-series expansion `hasFPowerSeriesOnBall_qMittagLeffler`, complex analyticity
   `analyticOnNhd_qMittagLeffler`, and uniform convergence on closed disks and compact subsets
   both for the series (`tendstoUniformlyOn_qMittagLeffler_closedBall`,
   `tendstoUniformlyOn_qMittagLeffler_isCompact`) and for every $m$-th termwise derivative
   (`tendstoUniformlyOn_qMittagLeffler_iteratedDeriv`).
3. **Real differentiability and Lipschitz continuity**: termwise real differentiation
   (`hasDerivAt_qMittagLefflerReal`, `differentiableOn_qMittagLefflerReal`), continuity of the
   real derivative (`continuousOn_deriv_qMittagLefflerReal`), and Lipschitz continuity on compact
   subintervals $[-r, r]$ (`lipschitzOnWith_qMittagLefflerReal`,
   `abs_qMittagLefflerReal_sub_le`).
4. **Non-vacuity and sharpness witnesses**: concrete evaluations and divergence at $q = 1/2$,
   $\alpha = \beta = 1$ (`qMittagLefflerOne_half_one_zero`,
   `qMittagLefflerReal_half_one_one_gt_one`, `not_summable_qMittagLeffler_witness_at_radius`).

## Main declarations

* `QCalculus.qMittagLefflerTerm`, `QCalculus.qMittagLeffler`, `QCalculus.qMittagLefflerReal`,
  `QCalculus.qMittagLefflerOne`, `QCalculus.qMittagLefflerTerm_def`,
  `QCalculus.qMittagLeffler_def`, `QCalculus.qMittagLefflerReal_def`,
  `QCalculus.qMittagLefflerOne_def`, `QCalculus.qMittagLeffler_zero`,
  `QCalculus.qMittagLefflerReal_zero`, `QCalculus.qMittagLefflerOne_zero`,
  `QCalculus.qMittagLeffler_ofReal`, `QCalculus.qMittagLefflerReal_eq_re`.
* `QCalculus.tendsto_qGamma_div_succ`, `QCalculus.tendsto_norm_qGamma_div_succ`,
  `QCalculus.summable_norm_qMittagLefflerTerm`, `QCalculus.summable_qMittagLefflerTerm`,
  `QCalculus.summable_abs_qMittagLefflerReal_term`,
  `QCalculus.not_summable_qMittagLefflerTerm_of_le_norm`,
  `QCalculus.hasFPowerSeriesOnBall_qMittagLeffler`, `QCalculus.analyticOnNhd_qMittagLeffler`,
  `QCalculus.tendstoUniformlyOn_qMittagLeffler_closedBall`,
  `QCalculus.tendstoUniformlyOn_qMittagLeffler_isCompact`,
  `QCalculus.iteratedDeriv_qMittagLefflerTerm`, `QCalculus.iteratedDeriv_qMittagLeffler`,
  `QCalculus.tendstoUniformlyOn_qMittagLeffler_iteratedDeriv_closedBall`,
  `QCalculus.tendstoUniformlyOn_qMittagLeffler_iteratedDeriv`.
* `QCalculus.hasDerivAt_qMittagLefflerReal`, `QCalculus.differentiableOn_qMittagLefflerReal`,
  `QCalculus.continuousOn_deriv_qMittagLefflerReal`, `QCalculus.lipschitzOnWith_qMittagLefflerReal`,
  `QCalculus.abs_qMittagLefflerReal_sub_le`.
* `QCalculus.qMittagLefflerOne_half_one_zero`, `QCalculus.qMittagLefflerReal_half_one_one_gt_one`,
  `QCalculus.not_summable_qMittagLeffler_witness_at_radius`.
-/

@[expose] public section

namespace QCalculus

open Filter Finset
open scoped Topology NNReal

/-! ### Definitions and basic evaluations of the $q$-Mittag-Leffler function -/

section Definitions

/-- The $k$-th series term $\frac{z^k}{\Gamma_q(\alpha k + \beta)}$ of the complex
$q$-Mittag-Leffler function $E_{\alpha, \beta}^{(q)}(z)$. -/
noncomputable def qMittagLefflerTerm (q α β : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  z ^ k / qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)

/-- Defining formula for `QCalculus.qMittagLefflerTerm`. -/
theorem qMittagLefflerTerm_def (q α β : ℝ) (z : ℂ) (k : ℕ) :
    qMittagLefflerTerm q α β z k = z ^ k / qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) :=
  rfl

/-- The two-parameter complex $q$-Mittag-Leffler function
$E_{\alpha, \beta}^{(q)}(z) = \sum_{k=0}^\infty \frac{z^k}{\Gamma_q(\alpha k + \beta)}$. -/
noncomputable def qMittagLeffler (q α β : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, qMittagLefflerTerm q α β z k

/-- Defining series formula for `QCalculus.qMittagLeffler`. -/
theorem qMittagLeffler_def (q α β : ℝ) (z : ℂ) :
    qMittagLeffler q α β z = ∑' k : ℕ, qMittagLefflerTerm q α β z k :=
  rfl

/-- The two-parameter real $q$-Mittag-Leffler function
$E_{\alpha, \beta}^{(q)}(x) =
\sum_{k=0}^\infty \frac{x^k}{\mathrm{Re}(\Gamma_q(\alpha k + \beta))}$.
When $0 < q < 1$, $\alpha > 0$, and $\beta > 0$, $\Gamma_q(\alpha k + \beta)$ is real and
strictly positive for every $k \in \mathbb{N}$. -/
noncomputable def qMittagLefflerReal (q α β x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re

/-- Defining series formula for `QCalculus.qMittagLefflerReal`. -/
theorem qMittagLefflerReal_def (q α β x : ℝ) :
    qMittagLefflerReal q α β x =
      ∑' k : ℕ, x ^ k / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re :=
  rfl

/-- The one-parameter real $q$-Mittag-Leffler function
$E_{\alpha}^{(q)}(x) = E_{\alpha, 1}^{(q)}(x)$. -/
noncomputable def qMittagLefflerOne (q α x : ℝ) : ℝ :=
  qMittagLefflerReal q α 1 x

/-- Defining formula for `QCalculus.qMittagLefflerOne`. -/
theorem qMittagLefflerOne_def (q α x : ℝ) :
    qMittagLefflerOne q α x = qMittagLefflerReal q α 1 x :=
  rfl

/-- Evaluation of `QCalculus.qMittagLeffler` at $z = 0$:
$E_{\alpha, \beta}^{(q)}(0) = \Gamma_q(\beta)^{-1}$. -/
@[simp, grind =]
theorem qMittagLeffler_zero (q α β : ℝ) :
    qMittagLeffler q α β 0 = (qGamma q (β : ℂ))⁻¹ := by
  rw [qMittagLeffler_def, tsum_eq_single 0]
  · simp [qMittagLefflerTerm_def, one_div]
  · intro k hk
    simp [qMittagLefflerTerm_def, hk]

/-- Evaluation of `QCalculus.qMittagLefflerReal` at $x = 0$:
$E_{\alpha, \beta}^{(q)}(0) = (\mathrm{Re}(\Gamma_q(\beta)))^{-1}$. -/
@[simp, grind =]
theorem qMittagLefflerReal_zero (q α β : ℝ) :
    qMittagLefflerReal q α β 0 = ((qGamma q (β : ℂ)).re)⁻¹ := by
  rw [qMittagLefflerReal_def, tsum_eq_single 0]
  · simp [one_div]
  · intro k hk
    simp [hk]

/-- Evaluation of `QCalculus.qMittagLefflerOne` at $x = 0$:
$E_{\alpha}^{(q)}(0) = 1$ for $0 < q < 1$. -/
@[simp, grind =]
theorem qMittagLefflerOne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℝ) :
    qMittagLefflerOne q α 0 = 1 := by
  rw [qMittagLefflerOne_def, qMittagLefflerReal_zero, Complex.ofReal_one, qGamma_one hq0 hq1]
  simp

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]
  exact hq1

private lemma qPochhammerInf_ofReal_im_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a : ℝ) : (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).im = 0 := by
  have hstar : star (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)) =
      TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
    rw [TauCeti.star_qPochhammerInf (norm_ofReal_lt_one hq0 hq1)]
    simp
  rw [← Complex.conj_eq_iff_im]
  exact hstar

private lemma qPochhammerInf_ofReal_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℝ} (ha : a < 1) : 0 < (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re := by
  have hne : TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero (norm_ofReal_lt_one hq0 hq1) fun k hk ↦ ?_
    have hlt : a * q ^ k < 1 := by
      rcases le_or_gt 0 a with ha0 | ha0
      · exact (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0.le hq1.le)).trans_lt ha
      · exact (mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hq0.le k)).trans_lt one_pos
    have hcast : ((a * q ^ k : ℝ) : ℂ) = 1 := by simpa using hk
    have hreal : a * q ^ k = 1 := Complex.ofReal_inj.mp hcast
    linarith
  have him : (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).im = 0 :=
    qPochhammerInf_ofReal_im_eq_zero hq0 hq1 a
  have hre_ne : (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re ≠ 0 := by
    intro h
    apply hne
    exact Complex.ext h him
  have htend : Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer a q m) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re) := by
    have hc := (Complex.continuous_re.tendsto _).comp
      (TauCeti.tendsto_qPochhammer (norm_ofReal_lt_one hq0 hq1) (a : ℂ))
    refine hc.congr fun m ↦ ?_
    change (TauCeti.qPochhammer (a : ℂ) (q : ℂ) m).re = TauCeti.qPochhammer a q m
    have hcast : TauCeti.qPochhammer (a : ℂ) (q : ℂ) m =
        ((TauCeti.qPochhammer a q m : ℝ) : ℂ) := by
      simpa using (TauCeti.map_qPochhammer (algebraMap ℝ ℂ) a q m).symm
    rw [hcast, Complex.ofReal_re]
  have hge : 0 ≤ (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ)).re :=
    ge_of_tendsto htend <| Eventually.of_forall fun m ↦
      (TauCeti.qPochhammer_pos ha hq0.le hq1.le m).le
  exact lt_of_le_of_ne hge hre_ne.symm

private lemma qGamma_ofReal_eq_ofReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℝ} :
    qGamma q (r : ℂ) =
      (((1 - q) ^ (1 - r) * (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)).re /
        (TauCeti.qPochhammerInf ((q ^ r : ℝ) : ℂ) (q : ℂ)).re : ℝ) : ℂ) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp1 : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) =
      ((TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)).re : ℂ) :=
    Complex.ext rfl (qPochhammerInf_ofReal_im_eq_zero hq0 hq1 q)
  have hp2 : TauCeti.qPochhammerInf ((q : ℂ) ^ (r : ℂ)) (q : ℂ) =
      ((TauCeti.qPochhammerInf ((q ^ r : ℝ) : ℂ) (q : ℂ)).re : ℂ) := by
    rw [← Complex.ofReal_cpow hq0.le r]
    exact Complex.ext rfl (qPochhammerInf_ofReal_im_eq_zero hq0 hq1 (q ^ r))
  rw [qGamma_def, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow h1q.le (1 - r), hp1, hp2]
  push_cast
  rfl

private lemma qGamma_ofReal_im_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℝ) :
    (qGamma q (r : ℂ)).im = 0 := by
  rw [qGamma_ofReal_eq_ofReal hq0 hq1, Complex.ofReal_im]

private lemma qGamma_ofReal_eq_ofReal_re {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℝ) :
    qGamma q (r : ℂ) = ((qGamma q (r : ℂ)).re : ℂ) :=
  Complex.ext rfl (qGamma_ofReal_im_eq_zero hq0 hq1 r)

private lemma qGamma_ofReal_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℝ} (hr : 0 < r) :
    0 < (qGamma q (r : ℂ)).re := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hqr : q ^ r < 1 := Real.rpow_lt_one hq0.le hq1 hr
  rw [qGamma_ofReal_eq_ofReal hq0 hq1, Complex.ofReal_re]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos h1q _) (qPochhammerInf_ofReal_re_pos hq0 hq1 hq1))
    (qPochhammerInf_ofReal_re_pos hq0 hq1 hqr)

private lemma arg_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    0 < α * (k : ℝ) + β := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith [mul_nonneg hα.le hk]

/-- Compatibility between the real and complex $q$-Mittag-Leffler functions:
`(qMittagLefflerReal q α β x : ℂ) = qMittagLeffler q α β x` for $0 < q < 1$ and
$\alpha, \beta, x \in \mathbb{R}$. -/
theorem qMittagLeffler_ofReal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α β x : ℝ) :
    (qMittagLefflerReal q α β x : ℂ) = qMittagLeffler q α β (x : ℂ) := by
  rw [qMittagLefflerReal_def, qMittagLeffler_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [qMittagLefflerTerm_def, qGamma_ofReal_eq_ofReal_re hq0 hq1 (α * (k : ℝ) + β)]
  push_cast
  rfl

/-- Real-part identity `qMittagLefflerReal q α β x = (qMittagLeffler q α β x).re`
for $0 < q < 1$ and $\alpha, \beta, x \in \mathbb{R}$. -/
theorem qMittagLefflerReal_eq_re {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α β x : ℝ) :
    qMittagLefflerReal q α β x = (qMittagLeffler q α β (x : ℂ)).re := by
  rw [← qMittagLeffler_ofReal hq0 hq1 α β x, Complex.ofReal_re]

end Definitions

/-! ### Ratio asymptotics, radius of convergence $(1 - q)^{-\alpha}$, and analyticity -/

section ConvergenceAndAnalyticity

private lemma tendsto_qPochhammerInf_cpow_linear {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) :
    Tendsto
      (fun k : ℕ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ))
      atTop (𝓝 1) := by
  refine TauCeti.tendsto_qPochhammerInf_of_tendsto_zero (norm_ofReal_lt_one hq0 hq1) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hexp : Tendsto (fun k : ℕ ↦ α * (k : ℝ) + β) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hα).atTop_add tendsto_const_nhds
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hrpow : Tendsto (fun k : ℕ ↦ q ^ (α * (k : ℝ) + β)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (hexp.atTop_mul_const_of_neg hlog)
    refine he.congr fun k ↦ ?_
    simp [Real.rpow_def_of_pos hq0, mul_comm]
  refine hrpow.congr fun k ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.ofReal_re]

/-- Complex $q$-Gamma ratio asymptotic: for $0 < q < 1$, $\alpha > 0$, and $\beta > 0$,
$\frac{\Gamma_q(\alpha k + \beta)}{\Gamma_q(\alpha (k + 1) + \beta)} \to (1 - q)^\alpha$
as $k \to \infty$. -/
theorem tendsto_qGamma_div_succ {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α)
    (hβ : 0 < β) :
    Tendsto
      (fun k : ℕ ↦
        qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) /
          qGamma q ((α * (k + 1) + β : ℝ) : ℂ))
      atTop (𝓝 (((1 - q) ^ α : ℝ) : ℂ)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1q.ne'
  have hp_q : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (norm_ofReal_lt_one hq0 hq1) (norm_ofReal_lt_one hq0 hq1)
  have hp_k : Tendsto
      (fun k : ℕ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ))
      atTop (𝓝 1) :=
    tendsto_qPochhammerInf_cpow_linear hq0 hq1 hα
  have hp_k1 : Tendsto
      (fun k : ℕ ↦
        TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k + 1) + β : ℝ) : ℂ)) (q : ℂ))
      atTop (𝓝 1) := by
    have hshift := hp_k.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun k ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hrat : Tendsto
      (fun k : ℕ ↦
        ((1 - q : ℝ) : ℂ) ^ (α : ℂ) *
          (TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k + 1) + β : ℝ) : ℂ)) (q : ℂ) /
            TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ)))
      atTop (𝓝 (((1 - q) ^ α : ℝ) : ℂ)) := by
    have h1 : Tendsto
        (fun k : ℕ ↦
          TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k + 1) + β : ℝ) : ℂ)) (q : ℂ) /
            TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ))
        atTop (𝓝 1) := by
      simpa only [Pi.div_def, div_one] using hp_k1.div hp_k one_ne_zero
    have hlim_rhs : ((1 - q : ℝ) : ℂ) ^ (α : ℂ) * 1 = (((1 - q) ^ α : ℝ) : ℂ) := by
      rw [mul_one, ← Complex.ofReal_cpow h1q.le α]
    exact hlim_rhs ▸ tendsto_const_nhds.mul h1
  refine hrat.congr fun k ↦ ?_
  have hre_k : 0 < (((α * (k : ℝ) + β : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; exact arg_pos hα hβ k
  have hre_k1 : 0 < (((α * (k + 1) + β : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    simpa [Nat.cast_add, Nat.cast_one] using arg_pos hα hβ (k + 1)
  have hpk_ne : TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) <| by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; exact Real.rpow_lt_one hq0.le hq1 hre_k
  have hpk1_ne : TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k + 1) + β : ℝ) : ℂ)) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) <| by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; exact Real.rpow_lt_one hq0.le hq1 hre_k1
  have hpow : ((1 - q : ℝ) : ℂ) ^ (1 - ((α * (k : ℝ) + β : ℝ) : ℂ)) =
      ((1 - q : ℝ) : ℂ) ^ (α : ℂ) *
        ((1 - q : ℝ) : ℂ) ^ (1 - ((α * (k + 1) + β : ℝ) : ℂ)) := by
    rw [← Complex.cpow_add _ _ h1q_ne]
    congr 1
    push_cast
    ring
  have hpow1_ne : ((1 - q : ℝ) : ℂ) ^ (1 - ((α * (k + 1) + β : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1q_ne]
    exact Complex.exp_ne_zero _
  rw [qGamma_def, qGamma_def, hpow]
  field_simp [hp_q, hpk_ne, hpk1_ne, hpow1_ne]

/-- Norm $q$-Gamma ratio asymptotic: for $0 < q < 1$, $\alpha > 0$, and $\beta > 0$,
$\left\|\frac{\Gamma_q(\alpha k + \beta)}{\Gamma_q(\alpha (k + 1) + \beta)}\right\| \to
(1 - q)^\alpha$ as $k \to \infty$. -/
theorem tendsto_norm_qGamma_div_succ {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α)
    (hβ : 0 < β) :
    Tendsto
      (fun k : ℕ ↦
        ‖qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) /
          qGamma q ((α * (k + 1) + β : ℝ) : ℂ)‖)
      atTop (𝓝 ((1 - q) ^ α)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hnorm := (tendsto_qGamma_div_succ hq0 hq1 hα hβ).norm
  rwa [Complex.norm_of_nonneg (Real.rpow_pos_of_pos h1q α).le] at hnorm

private lemma tendsto_qGamma_succ_div_norm {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    Tendsto
      (fun k : ℕ ↦
        ‖(qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ))⁻¹‖ /
          ‖(qGamma q ((α * (k + 1) + β : ℝ) : ℂ))⁻¹‖)
      atTop (𝓝 ((1 - q) ^ (-α))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpow_ne : (1 - q) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1q α).ne'
  have hinv := (tendsto_norm_qGamma_div_succ hq0 hq1 hα hβ).inv₀ hpow_ne
  rw [← Real.rpow_neg h1q.le] at hinv
  refine hinv.congr fun k ↦ ?_
  rw [norm_inv, norm_inv, norm_div, inv_div_inv, inv_div]

/-- Absolute summability of the $q$-Mittag-Leffler series on the open disk
$|z| < (1 - q)^{-\alpha}$. -/
theorem summable_norm_qMittagLefflerTerm {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) {z : ℂ} (hz : ‖z‖ < (1 - q) ^ (-α)) :
    Summable fun k : ℕ ↦ ‖qMittagLefflerTerm q α β z k‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp [qMittagLefflerTerm_def, Finset.mem_singleton.not.mp hk]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlim : Tendsto
      (fun k : ℕ ↦ ‖qMittagLefflerTerm q α β z (k + 1)‖ / ‖qMittagLefflerTerm q α β z k‖)
      atTop (𝓝 (‖z‖ * (1 - q) ^ α)) := by
    have hmul := tendsto_const_nhds (x := ‖z‖).mul (tendsto_norm_qGamma_div_succ hq0 hq1 hα hβ)
    refine hmul.congr fun k ↦ ?_
    have hk_ne : qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) ≠ 0 :=
      qGamma_ne_zero hq0 hq1 (by rw [Complex.ofReal_re]; exact arg_pos hα hβ k)
    have hk1_ne : qGamma q ((α * (k + 1) + β : ℝ) : ℂ) ≠ 0 :=
      qGamma_ne_zero hq0 hq1 <| by
        rw [Complex.ofReal_re]
        simpa [Nat.cast_add, Nat.cast_one] using arg_pos hα hβ (k + 1)
    have hterm_k : ‖qMittagLefflerTerm q α β z k‖ ≠ 0 := by
      rw [qMittagLefflerTerm_def, norm_div]
      exact div_ne_zero (norm_ne_zero_iff.mpr (pow_ne_zero _ hz0)) (norm_ne_zero_iff.mpr hk_ne)
    simp only [qMittagLefflerTerm_def, norm_div, norm_mul, norm_pow, pow_succ',
      Nat.cast_add, Nat.cast_one]
    field_simp [hterm_k, norm_ne_zero_iff.mpr hk_ne, norm_ne_zero_iff.mpr hk1_ne]
  have hr_lt : ‖z‖ * (1 - q) ^ α < 1 := by
    have hpow_pos : 0 < (1 - q) ^ α := Real.rpow_pos_of_pos h1q α
    rw [Real.rpow_neg h1q.le] at hz
    calc ‖z‖ * (1 - q) ^ α < ((1 - q) ^ α)⁻¹ * (1 - q) ^ α :=
          mul_lt_mul_of_pos_right hz hpow_pos
      _ = 1 := inv_mul_cancel₀ hpow_pos.ne'
  refine summable_of_ratio_test_tendsto_lt_one hr_lt ?_ ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hk_ne : qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) ≠ 0 :=
      qGamma_ne_zero hq0 hq1 (by rw [Complex.ofReal_re]; exact arg_pos hα hβ k)
    rw [qMittagLefflerTerm_def, norm_ne_zero_iff]
    exact div_ne_zero (pow_ne_zero _ hz0) hk_ne
  · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hlim

/-- Termwise summability of the complex $q$-Mittag-Leffler series on the open disk
$|z| < (1 - q)^{-\alpha}$. -/
theorem summable_qMittagLefflerTerm {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) {z : ℂ} (hz : ‖z‖ < (1 - q) ^ (-α)) :
    Summable (qMittagLefflerTerm q α β z) :=
  (summable_norm_qMittagLefflerTerm hq0 hq1 hα hβ hz).of_norm

/-- Absolute summability of the real $q$-Mittag-Leffler series on $|x| < (1 - q)^{-\alpha}$. -/
theorem summable_abs_qMittagLefflerReal_term {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : |x| < (1 - q) ^ (-α)) :
    Summable fun k : ℕ ↦ |x ^ k / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re| := by
  have hz : ‖(x : ℂ)‖ < (1 - q) ^ (-α) := by simpa [Complex.norm_real] using hx
  refine (summable_norm_qMittagLefflerTerm hq0 hq1 hα hβ hz).congr fun k ↦ ?_
  rw [qMittagLefflerTerm_def, qGamma_ofReal_eq_ofReal_re hq0 hq1 (α * (k : ℝ) + β)]
  norm_cast

/-- Sharpness of the radius of convergence: for $(1 - q)^{-\alpha} \le \|z\|$, the
$q$-Mittag-Leffler series diverges (its general term does not tend to $0$). -/
theorem not_summable_qMittagLefflerTerm_of_le_norm {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (β : ℝ) {z : ℂ} (hz : (1 - q) ^ (-α) ≤ ‖z‖) :
    ¬ Summable (qMittagLefflerTerm q α β z) := by
  intro hsum
  have hlim_zero : Tendsto (fun k : ℕ ↦ ‖qMittagLefflerTerm q α β z k‖) atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop, norm_zero] using hsum.tendsto_cofinite_zero.norm
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_q_ne : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (norm_ofReal_lt_one hq0 hq1) (norm_ofReal_lt_one hq0 hq1)
  have hp_q_pos : 0 < ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ :=
    norm_pos_iff.mpr hp_q_ne
  let c : ℝ := (1 / 2) * (1 - q) ^ (β - 1) / ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖
  have hc_pos : 0 < c := by positivity
  have hp_k_norm : Tendsto
      (fun k : ℕ ↦ ‖TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ)‖)
      atTop (𝓝 1) := by
    simpa using (tendsto_qPochhammerInf_cpow_linear hq0 hq1 hα).norm
  have hev_ge_half : ∀ᶠ k : ℕ in atTop,
      1 / 2 ≤ ‖TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ)‖ :=
    hp_k_norm.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_lt_c : ∀ᶠ k : ℕ in atTop, ‖qMittagLefflerTerm q α β z k‖ < c :=
    hlim_zero.eventually (gt_mem_nhds hc_pos)
  obtain ⟨k, hk_half, hk_lt⟩ := (hev_ge_half.and hev_lt_c).exists
  have hnorm_term : c ≤ ‖qMittagLefflerTerm q α β z k‖ := by
    have hpow_ge : (1 : ℝ) ≤ (‖z‖ * (1 - q) ^ α) ^ k := by
      refine one_le_pow₀ ?_
      rw [Real.rpow_neg h1q.le] at hz
      exact (inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos h1q α)).mp hz |>.trans_eq
        (mul_comm _ _)
    have hnorm_gamma :
        ‖qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖ =
          (1 - q) ^ (1 - (α * (k : ℝ) + β)) * ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ /
            ‖TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ)‖ := by
      rw [qGamma_def, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1q]
      simp [Complex.ofReal_re]
    have hpow_split :
        ‖z‖ ^ k / (1 - q) ^ (1 - (α * (k : ℝ) + β)) =
          (‖z‖ * (1 - q) ^ α) ^ k * (1 - q) ^ (β - 1) := by
      have h1 : (1 - q) ^ (1 - (α * (k : ℝ) + β)) =
          (1 - q) ^ (1 - β) * ((1 - q) ^ (-α)) ^ k := by
        rw [← Real.rpow_natCast ((1 - q) ^ (-α)) k, ← Real.rpow_mul h1q.le,
          ← Real.rpow_add h1q]
        congr 1
        ring
      have h2 : ((1 - q) ^ (1 - β))⁻¹ = (1 - q) ^ (β - 1) := by
        rw [← Real.rpow_neg h1q.le]
        congr 1
        ring
      have h3 : ((1 - q) ^ (-α))⁻¹ = (1 - q) ^ α := by
        rw [← Real.rpow_neg h1q.le]
        simp
      rw [h1, div_mul_eq_div_div, div_right_comm, ← div_pow, div_eq_mul_inv, h2, div_eq_mul_inv,
        h3]
    have hrew :
        ‖z‖ ^ k * ‖TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ)‖ /
            ((1 - q) ^ (1 - (α * (k : ℝ) + β)) * ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖) =
          (‖z‖ ^ k / (1 - q) ^ (1 - (α * (k : ℝ) + β))) *
            ‖TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ)‖ /
            ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ := by ring
    rw [qMittagLefflerTerm_def, norm_div, norm_pow, hnorm_gamma, div_div_eq_mul_div, hrew,
      hpow_split]
    calc
      c = 1 * (1 - q) ^ (β - 1) * (1 / 2) / ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ := by
          dsimp only [c]; ring
      _ ≤ (‖z‖ * (1 - q) ^ α) ^ k * (1 - q) ^ (β - 1) *
            ‖TauCeti.qPochhammerInf ((q : ℂ) ^ ((α * (k : ℝ) + β : ℝ) : ℂ)) (q : ℂ)‖ /
            ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ := by
          gcongr
  linarith

/-- Power-series representation of `QCalculus.qMittagLeffler` at $0$ on the disk of
convergence $(1 - q)^{-\alpha}$. -/
theorem hasFPowerSeriesOnBall_qMittagLeffler {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    HasFPowerSeriesOnBall (qMittagLeffler q α β)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k : ℕ ↦ (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ))⁻¹))
      0 (ENNReal.ofReal ((1 - q) ^ (-α))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hR_pos : 0 < (1 - q) ^ (-α) := Real.rpow_pos_of_pos h1q (-α)
  let rNN : ℝ≥0 := ⟨(1 - q) ^ (-α), hR_pos.le⟩
  have hrNN_ne : rNN ≠ 0 := NNReal.coe_ne_zero.mp hR_pos.ne'
  let coeff : ℕ → ℂ := fun k ↦ (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ))⁻¹
  let p := FormalMultilinearSeries.ofScalars ℂ coeff
  have hrad : p.radius = ENNReal.ofReal ((1 - q) ^ (-α)) := by
    have hlim : Tendsto (fun n : ℕ ↦ ‖coeff n‖ / ‖coeff n.succ‖) atTop (𝓝 (rNN : ℝ)) := by
      refine (tendsto_qGamma_succ_div_norm hq0 hq1 hα hβ).congr fun n ↦ ?_
      dsimp only [coeff]
      simp [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    have h := FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ coeff hrNN_ne hlim
    rwa [ENNReal.ofReal_eq_coe_nnreal hR_pos.le]
  have hpos : 0 < p.radius := by
    rw [hrad]
    exact ENNReal.ofReal_pos.mpr hR_pos
  have hsum_eq : p.sum = qMittagLeffler q α β := by
    ext z
    rw [FormalMultilinearSeries.sum, qMittagLeffler_def]
    refine tsum_congr fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, qMittagLefflerTerm_def,
      div_eq_inv_mul]
  simpa only [hrad, hsum_eq] using p.hasFPowerSeriesOnBall hpos

/-- Analyticity of `QCalculus.qMittagLeffler` on the open disk of radius $(1 - q)^{-\alpha}$. -/
theorem analyticOnNhd_qMittagLeffler {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    AnalyticOnNhd ℂ (qMittagLeffler q α β) (Metric.ball 0 ((1 - q) ^ (-α))) := by
  have hps := hasFPowerSeriesOnBall_qMittagLeffler hq0 hq1 hα hβ
  have heball : Metric.eball (0 : ℂ) (ENNReal.ofReal ((1 - q) ^ (-α))) =
      Metric.ball 0 ((1 - q) ^ (-α)) := by
    ext z
    simp [Metric.mem_ball, dist_zero_right]
  rw [← heball]
  exact hps.analyticOnNhd

/-- Uniform convergence of the partial sums of `QCalculus.qMittagLeffler` on every closed
disk $\overline{B}(0, r)$ with $r < (1 - q)^{-\alpha}$. -/
theorem tendstoUniformlyOn_qMittagLeffler_closedBall {q α β r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) (hr : r < (1 - q) ^ (-α)) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ range N, qMittagLefflerTerm q α β z k)
      (qMittagLeffler q α β) atTop (Metric.closedBall 0 r) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · simp [Metric.closedBall_eq_empty.mpr hr0, tendstoUniformlyOn_empty]
  have hnorm_r : ‖(r : ℂ)‖ < (1 - q) ^ (-α) := by
    rwa [Complex.norm_of_nonneg hr0]
  have hsum : Summable fun k : ℕ ↦ ‖qMittagLefflerTerm q α β (r : ℂ) k‖ :=
    summable_norm_qMittagLefflerTerm hq0 hq1 hα hβ hnorm_r
  refine tendstoUniformlyOn_tsum_nat hsum fun k z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [qMittagLefflerTerm_def, qMittagLefflerTerm_def, norm_div, norm_div, norm_pow, norm_pow,
    Complex.norm_of_nonneg hr0]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)

/-- Uniform convergence of the partial sums of `QCalculus.qMittagLeffler` on every compact
subset $K \subseteq B(0, (1 - q)^{-\alpha})$. -/
theorem tendstoUniformlyOn_qMittagLeffler_isCompact {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ Metric.ball 0 ((1 - q) ^ (-α))) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ range N, qMittagLefflerTerm q α β z k)
      (qMittagLeffler q α β) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hr : ‖z₀‖ < (1 - q) ^ (-α) := by
    simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz₀
  refine (tendstoUniformlyOn_qMittagLeffler_closedBall hq0 hq1 hα hβ hr).mono fun z hz ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using hmax hz

/-- Explicit formula for the $m$-th derivative of the $k$-th $q$-Mittag-Leffler term. -/
theorem iteratedDeriv_qMittagLefflerTerm (q α β : ℝ) (m k : ℕ) (z : ℂ) :
    iteratedDeriv m (fun w : ℂ ↦ qMittagLefflerTerm q α β w k) z =
      (Nat.descFactorial k m : ℂ) * z ^ (k - m) / qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) := by
  have hfun : (fun w : ℂ ↦ qMittagLefflerTerm q α β w k) =
      fun w : ℂ ↦ w ^ k / qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) := rfl
  rw [hfun, iteratedDeriv_div_const, iteratedDeriv_pow]

private lemma summable_norm_iteratedDeriv_qMittagLefflerTerm {q α β r : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hα : 0 < α) (hβ : 0 < β) (hr0 : 0 ≤ r) (hr : r < (1 - q) ^ (-α))
    (m : ℕ) :
    Summable fun k : ℕ ↦
      ‖(Nat.descFactorial k m : ℂ) * (r : ℂ) ^ (k - m) /
        qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖ := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {m}) fun k hk ↦ ?_
    have hkm : k ≠ m := Finset.mem_singleton.not.mp hk
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [Nat.sub_ne_zero_iff_lt.mpr hgt]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
  let R := (1 - q) ^ (-α)
  let r₁ := (r + R) / 2
  have hr_lt_r1 : r < r₁ := by dsimp only [r₁]; linarith
  have hr1_lt_R : r₁ < R := by dsimp only [r₁]; linarith
  have hr1_pos : 0 < r₁ := lt_trans hr_pos hr_lt_r1
  have hq_lt1 : r / r₁ < 1 := (div_lt_one hr1_pos).mpr hr_lt_r1
  have hq_nn : 0 ≤ r / r₁ := by positivity
  have htend0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * (r / r₁) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one m
      (by rwa [abs_of_nonneg hq_nn])
  obtain ⟨N, hN⟩ := (htend0.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  have hsum_r1 : Summable fun k : ℕ ↦ ‖qMittagLefflerTerm q α β (r₁ : ℂ) k‖ :=
    summable_norm_qMittagLefflerTerm hq0 hq1 hα hβ (by rwa [Complex.norm_of_nonneg hr1_pos.le])
  have hsum_scaled : Summable fun k : ℕ ↦ r ^ (-m : ℤ) * ‖qMittagLefflerTerm q α β (r₁ : ℂ) k‖ :=
    hsum_r1.mul_left _
  refine Summable.of_norm_bounded_eventually_nat hsum_scaled ?_
  filter_upwards [eventually_ge_atTop (max N m)] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hkN : N ≤ k := (le_max_left _ _).trans hk
  have hkm : m ≤ k := (le_max_right _ _).trans hk
  have hk_bound : (Nat.descFactorial k m : ℝ) * (r / r₁) ^ k ≤ 1 := by
    have hdesc : (Nat.descFactorial k m : ℝ) ≤ (k : ℝ) ^ m := by
      exact_mod_cast Nat.descFactorial_le_pow k m
    calc (Nat.descFactorial k m : ℝ) * (r / r₁) ^ k
        ≤ (k : ℝ) ^ m * (r / r₁) ^ k :=
          mul_le_mul_of_nonneg_right hdesc (pow_nonneg hq_nn k)
      _ ≤ 1 := (hN k hkN).le
  have hpow_eq : r ^ (k - m) = r ^ (-m : ℤ) * r ^ k := by
    rw [← zpow_natCast r (k - m), ← zpow_natCast r k, ← zpow_add₀ hr_pos.ne']
    congr 1
    omega
  simp only [qMittagLefflerTerm_def, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_of_nonneg hr0, Complex.norm_of_nonneg hr1_pos.le, hpow_eq]
  calc
    (Nat.descFactorial k m : ℝ) * (r ^ (-m : ℤ) * r ^ k) /
        ‖qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖
        = r ^ (-m : ℤ) * ((Nat.descFactorial k m : ℝ) * (r / r₁) ^ k) *
            (r₁ ^ k / ‖qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖) := by
          have hr1_pow_ne : r₁ ^ k ≠ 0 := pow_ne_zero k hr1_pos.ne'
          rw [div_pow]
          field_simp [hr1_pow_ne]
    _ ≤ r ^ (-m : ℤ) * 1 * (r₁ ^ k / ‖qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖) := by
          gcongr
    _ = r ^ (-m : ℤ) * (r₁ ^ k / ‖qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖) := by ring

/-- Uniform convergence of the $m$-th termwise derivatives of `QCalculus.qMittagLeffler`
on every closed disk $\overline{B}(0, r)$ with $r < (1 - q)^{-\alpha}$. -/
theorem tendstoUniformlyOn_qMittagLeffler_iteratedDeriv_closedBall {q α β r : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hα : 0 < α) (hβ : 0 < β) (hr : r < (1 - q) ^ (-α)) (m : ℕ) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦
        ∑ k ∈ range N, iteratedDeriv m (fun w : ℂ ↦ qMittagLefflerTerm q α β w k) z)
      (fun z : ℂ ↦ ∑' k : ℕ, iteratedDeriv m (fun w : ℂ ↦ qMittagLefflerTerm q α β w k) z)
      atTop (Metric.closedBall 0 r) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · simp [Metric.closedBall_eq_empty.mpr hr0, tendstoUniformlyOn_empty]
  have hsum := summable_norm_iteratedDeriv_qMittagLefflerTerm hq0 hq1 hα hβ hr0 hr m
  refine tendstoUniformlyOn_tsum_nat hsum fun k z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [iteratedDeriv_qMittagLefflerTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_of_nonneg hr0]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (Nat.cast_nonneg _))
    (norm_nonneg _)

/-- Termwise $m$-th differentiation of `QCalculus.qMittagLeffler` on the open disk
$B(0, (1 - q)^{-\alpha})$. -/
theorem iteratedDeriv_qMittagLeffler {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) (m : ℕ) {z : ℂ} (hz : ‖z‖ < (1 - q) ^ (-α)) :
    iteratedDeriv m (qMittagLeffler q α β) z =
      ∑' k : ℕ, iteratedDeriv m (fun w : ℂ ↦ qMittagLefflerTerm q α β w k) z := by
  induction m generalizing z with
  | zero =>
    simp [iteratedDeriv_zero, qMittagLeffler_def]
  | succ m ih =>
    let r : ℝ := (‖z‖ + (1 - q) ^ (-α)) / 2
    have hz_lt_r : ‖z‖ < r := by dsimp only [r]; linarith
    have hr_lt : r < (1 - q) ^ (-α) := by dsimp only [r]; linarith
    have hr0 : 0 ≤ r := (norm_nonneg z).trans hz_lt_r.le
    have hball_eq :
        Set.EqOn (iteratedDeriv m (qMittagLeffler q α β))
          (fun w : ℂ ↦ ∑' k : ℕ, iteratedDeriv m (fun u : ℂ ↦ qMittagLefflerTerm q α β u k) w)
          (Metric.ball 0 r) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact ih (hw.trans hr_lt)
    have hderiv_eq :
        iteratedDeriv (m + 1) (qMittagLeffler q α β) z =
          deriv (fun w : ℂ ↦
            ∑' k : ℕ, iteratedDeriv m (fun u : ℂ ↦ qMittagLefflerTerm q α β u k) w) z := by
      rw [iteratedDeriv_succ]
      exact (hball_eq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hz_lt_r))).deriv_eq
    have hsum_u := summable_norm_iteratedDeriv_qMittagLefflerTerm hq0 hq1 hα hβ hr0 hr_lt (m + 1)
    have hterm_deriv :
        ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
          HasDerivAt (fun u : ℂ ↦ iteratedDeriv m (fun v : ℂ ↦ qMittagLefflerTerm q α β v k) u)
            (iteratedDeriv (m + 1) (fun v : ℂ ↦ qMittagLefflerTerm q α β v k) w) w := by
      intro k w _
      rw [iteratedDeriv_succ]
      have hdiff : Differentiable ℂ (fun v : ℂ ↦ iteratedDeriv m
          (fun u : ℂ ↦ qMittagLefflerTerm q α β u k) v) := by
        have heq : (fun v : ℂ ↦ iteratedDeriv m (fun u : ℂ ↦ qMittagLefflerTerm q α β u k) v) =
            fun v : ℂ ↦ (Nat.descFactorial k m : ℂ) * v ^ (k - m) /
              qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ) :=
          funext (iteratedDeriv_qMittagLefflerTerm q α β m k)
        rw [heq]
        fun_prop
      exact hdiff.differentiableAt.hasDerivAt
    have hterm_bound :
        ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
          ‖iteratedDeriv (m + 1) (fun v : ℂ ↦ qMittagLefflerTerm q α β v k) w‖ ≤
            ‖(Nat.descFactorial k (m + 1) : ℂ) * (r : ℂ) ^ (k - (m + 1)) /
              qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖ := by
      intro k w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [iteratedDeriv_qMittagLefflerTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
        norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_of_nonneg hr0]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le _) (Nat.cast_nonneg _))
        (norm_nonneg _)
    have h0_sum : Summable (fun k : ℕ ↦
        iteratedDeriv m (fun v : ℂ ↦ qMittagLefflerTerm q α β v k) 0) := by
      refine summable_of_ne_finset_zero (s := {m}) fun k hk ↦ ?_
      have hkm : k ≠ m := Finset.mem_singleton.not.mp hk
      rw [iteratedDeriv_qMittagLefflerTerm]
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [Nat.sub_ne_zero_iff_lt.mpr hgt]
    have hhas : HasDerivAt
        (fun w : ℂ ↦ ∑' k : ℕ, iteratedDeriv m (fun u : ℂ ↦ qMittagLefflerTerm q α β u k) w)
        (∑' k : ℕ, iteratedDeriv (m + 1) (fun v : ℂ ↦ qMittagLefflerTerm q α β v k) z) z :=
      hasDerivAt_tsum_of_isPreconnected hsum_u Metric.isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected hterm_deriv hterm_bound
        (by simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt (norm_nonneg z) hz_lt_r)
        h0_sum (by simpa [Metric.mem_ball, dist_zero_right] using hz_lt_r)
    rw [hderiv_eq, hhas.deriv]

/-- Uniform convergence of the $m$-th termwise derivatives of `QCalculus.qMittagLeffler` to
`iteratedDeriv m (qMittagLeffler q α β)` on every compact subset
$K \subseteq B(0, (1 - q)^{-\alpha})$. -/
theorem tendstoUniformlyOn_qMittagLeffler_iteratedDeriv {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) (m : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ Metric.ball 0 ((1 - q) ^ (-α))) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦
        ∑ k ∈ range N, iteratedDeriv m (fun w : ℂ ↦ qMittagLefflerTerm q α β w k) z)
      (iteratedDeriv m (qMittagLeffler q α β)) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hr : ‖z₀‖ < (1 - q) ^ (-α) := by
    simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz₀
  have hunif := (tendstoUniformlyOn_qMittagLeffler_iteratedDeriv_closedBall
    hq0 hq1 hα hβ hr m).mono fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hmax hz
  refine hunif.congr_right fun z hz ↦ ?_
  have hz_lt : ‖z‖ < (1 - q) ^ (-α) := by
    simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz
  exact (iteratedDeriv_qMittagLeffler hq0 hq1 hα hβ m hz_lt).symm

end ConvergenceAndAnalyticity

/-! ### Real differentiability and Lipschitz continuity on compact intervals -/

section RealCalculus

/-- Termwise differentiability of `QCalculus.qMittagLefflerReal` on the open interval
$(-(1 - q)^{-\alpha}, (1 - q)^{-\alpha})$. -/
theorem hasDerivAt_qMittagLefflerReal {q α β x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 < α)
    (hβ : 0 < β) (hx : |x| < (1 - q) ^ (-α)) :
    HasDerivAt (qMittagLefflerReal q α β)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ k /
        (qGamma q ((α * ((k + 1 : ℕ) : ℝ) + β : ℝ) : ℂ)).re) x := by
  let R := (1 - q) ^ (-α)
  let r : ℝ := (|x| + R) / 2
  have hx_lt_r : |x| < r := by dsimp only [r]; linarith
  have hr_lt : r < R := by dsimp only [r]; linarith
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx_lt_r.le
  have hsum_u := summable_norm_iteratedDeriv_qMittagLefflerTerm hq0 hq1 hα hβ hr0 hr_lt 1
  let u : ℕ → ℝ := fun k ↦
    ‖(Nat.descFactorial k 1 : ℂ) * (r : ℂ) ^ (k - 1) /
      qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)‖
  have hterm_deriv :
      ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) r →
        HasDerivAt (fun t : ℝ ↦ t ^ k / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re)
          ((k : ℝ) * y ^ (k - 1) / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re) y := by
    intro k y _
    exact ((hasDerivAt_pow k y).div_const _).congr_deriv (by ring)
  have hterm_bound :
      ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) r →
        ‖(k : ℝ) * y ^ (k - 1) / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re‖ ≤ u k := by
    intro k y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    dsimp only [u]
    rw [Nat.descFactorial_one, qGamma_ofReal_eq_ofReal_re hq0 hq1 (α * (k : ℝ) + β),
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
      abs_of_nonneg hr0]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy.le _) (Nat.cast_nonneg _))
      (abs_nonneg _)
  have h0_sum : Summable fun k : ℕ ↦ (0 : ℝ) ^ k / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [Finset.mem_singleton.not.mp hk]
  have hhas := hasDerivAt_tsum_of_isPreconnected hsum_u Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hterm_deriv hterm_bound
    (by simpa [Metric.mem_ball, Real.dist_eq] using lt_of_le_of_lt (abs_nonneg x) hx_lt_r)
    h0_sum (by simpa [Metric.mem_ball, Real.dist_eq] using hx_lt_r)
  have hfun_eq : (fun y : ℝ ↦ ∑' k : ℕ, y ^ k / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re) =
      qMittagLefflerReal q α β :=
    funext fun y ↦ (qMittagLefflerReal_def q α β y).symm
  have hderiv_shift :
      (∑' k : ℕ, (k : ℝ) * x ^ (k - 1) / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re) =
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ k /
          (qGamma q ((α * ((k + 1 : ℕ) : ℝ) + β : ℝ) : ℂ)).re := by
    have hsumm : Summable fun k : ℕ ↦
        (k : ℝ) * x ^ (k - 1) / (qGamma q ((α * (k : ℝ) + β : ℝ) : ℂ)).re := by
      refine (hsum_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
      exact hterm_bound k x (by simpa [Metric.mem_ball, Real.dist_eq] using hx_lt_r)
    rw [hsumm.tsum_eq_zero_add]
    simp [Nat.cast_add, Nat.cast_one]
  rwa [hfun_eq, hderiv_shift] at hhas

/-- Differentiability of `QCalculus.qMittagLefflerReal` on
$(-(1 - q)^{-\alpha}, (1 - q)^{-\alpha})$. -/
theorem differentiableOn_qMittagLefflerReal {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    DifferentiableOn ℝ (qMittagLefflerReal q α β) (Metric.ball (0 : ℝ) ((1 - q) ^ (-α))) := by
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact (hasDerivAt_qMittagLefflerReal hq0 hq1 hα hβ hx).differentiableAt.differentiableWithinAt

/-- Continuity of the derivative of `QCalculus.qMittagLefflerReal` on
$(-(1 - q)^{-\alpha}, (1 - q)^{-\alpha})$. -/
theorem continuousOn_deriv_qMittagLefflerReal {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (deriv (qMittagLefflerReal q α β))
      (Metric.ball (0 : ℝ) ((1 - q) ^ (-α))) := by
  have han : AnalyticOnNhd ℂ (qMittagLeffler q α β) (Metric.ball 0 ((1 - q) ^ (-α))) :=
    analyticOnNhd_qMittagLeffler hq0 hq1 hα hβ
  have hcont_c : ContinuousOn (deriv (qMittagLeffler q α β))
      (Metric.ball 0 ((1 - q) ^ (-α))) :=
    han.deriv.continuousOn
  have hcomp : ContinuousOn (fun x : ℝ ↦ (deriv (qMittagLeffler q α β) (x : ℂ)).re)
      (Metric.ball (0 : ℝ) ((1 - q) ^ (-α))) := by
    refine Complex.continuous_re.comp_continuousOn <| hcont_c.comp
      Complex.continuous_ofReal.continuousOn fun x hx ↦ ?_
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hx
  refine hcomp.congr fun x hx ↦ ?_
  have hxc : (x : ℂ) ∈ Metric.ball (0 : ℂ) ((1 - q) ^ (-α)) := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hx
  have hdiff_c : HasDerivAt (qMittagLeffler q α β) (deriv (qMittagLeffler q α β) (x : ℂ))
      (x : ℂ) :=
    (han (x : ℂ) hxc).differentiableAt.hasDerivAt
  have hdiff_r : HasDerivAt (fun y : ℝ ↦ (qMittagLeffler q α β (y : ℂ)).re)
      (deriv (qMittagLeffler q α β) (x : ℂ)).re x := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiff_c.comp_ofReal
    simpa [Function.comp_def] using hre
  have hfun : (fun y : ℝ ↦ (qMittagLeffler q α β (y : ℂ)).re) = qMittagLefflerReal q α β :=
    funext fun y ↦ (qMittagLefflerReal_eq_re hq0 hq1 α β y).symm
  rw [hfun] at hdiff_r
  exact hdiff_r.deriv

/-- Lipschitz continuity of `QCalculus.qMittagLefflerReal` on every compact subinterval
$[-r, r] \subseteq (-(1 - q)^{-\alpha}, (1 - q)^{-\alpha})$ with explicit Lipschitz constant
$\sup_{u \in [-r, r]} |(E_{\alpha,\beta}^{(q)})'(u)|$. -/
theorem lipschitzOnWith_qMittagLefflerReal {q α β r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) (hr : r < (1 - q) ^ (-α)) :
    LipschitzOnWith
      ⟨sSup ((fun x : ℝ ↦ |deriv (qMittagLefflerReal q α β) x|) '' Set.Icc (-r) r),
        Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _⟩
      (qMittagLefflerReal q α β) (Set.Icc (-r) r) := by
  have hsub : Set.Icc (-r) r ⊆ Metric.ball (0 : ℝ) ((1 - q) ^ (-α)) := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_lt_of_le (neg_lt_neg hr) hx.1, lt_of_le_of_lt hx.2 hr⟩
  have hcont_abs : ContinuousOn (fun x : ℝ ↦ |deriv (qMittagLefflerReal q α β) x|)
      (Set.Icc (-r) r) :=
    continuous_abs.comp_continuousOn
      ((continuousOn_deriv_qMittagLefflerReal hq0 hq1 hα hβ).mono hsub)
  have hbdd : BddAbove ((fun x : ℝ ↦ |deriv (qMittagLefflerReal q α β) x|) '' Set.Icc (-r) r) :=
    (isCompact_Icc.image_of_continuousOn hcont_abs).bddAbove
  refine (convex_Icc (-r) r).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_
  · intro x hx
    have hx' : |x| < (1 - q) ^ (-α) := by
      simpa [Metric.mem_ball, Real.dist_eq] using hsub hx
    exact (hasDerivAt_qMittagLefflerReal hq0 hq1 hα hβ hx').differentiableAt
  · intro x hx
    change ‖deriv (qMittagLefflerReal q α β) x‖ ≤
      sSup ((fun u : ℝ ↦ |deriv (qMittagLefflerReal q α β) u|) '' Set.Icc (-r) r)
    rw [Real.norm_eq_abs]
    exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Explicit real-valued Lipschitz bound for `QCalculus.qMittagLefflerReal` on $[-r, r]$
with $r < (1 - q)^{-\alpha}$. -/
theorem abs_qMittagLefflerReal_sub_le {q α β r x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα : 0 < α) (hβ : 0 < β) (hr : r < (1 - q) ^ (-α))
    (hx : x ∈ Set.Icc (-r) r) (hy : y ∈ Set.Icc (-r) r) :
    |qMittagLefflerReal q α β x - qMittagLefflerReal q α β y| ≤
      sSup ((fun u : ℝ ↦ |deriv (qMittagLefflerReal q α β) u|) '' Set.Icc (-r) r) * |x - y| := by
  have hlip := lipschitzOnWith_qMittagLefflerReal hq0 hq1 hα hβ hr
  have hdist := hlip.dist_le_mul x hx y hy
  simp only [Real.dist_eq] at hdist
  exact hdist

end RealCalculus

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete unit evaluation witness $E_1^{(1/2)}(0) = 1$. -/
theorem qMittagLefflerOne_half_one_zero : qMittagLefflerOne (1 / 2) 1 0 = 1 :=
  qMittagLefflerOne_zero (by norm_num) (by norm_num) 1

/-- Concrete convergence and non-triviality witness at $q = 1/2$, $\alpha = \beta = 1$, $z = 1$:
the series converges and $1 < E_{1, 1}^{(1/2)}(1)$. -/
theorem qMittagLefflerReal_half_one_one_gt_one :
    Summable (qMittagLefflerTerm (1 / 2) 1 1 1) ∧ 1 < qMittagLefflerReal (1 / 2) 1 1 1 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hrad : (1 - (1 / 2 : ℝ)) ^ (-(1 : ℝ)) = 2 := by norm_num
  have hsum_c : Summable (qMittagLefflerTerm (1 / 2) 1 1 1) :=
    summable_qMittagLefflerTerm hq0 hq1 one_pos one_pos (by rw [norm_one, hrad]; norm_num)
  have hsum_r :
      Summable fun k : ℕ ↦ (1 : ℝ) ^ k / (qGamma (1 / 2) ((1 * (k : ℝ) + 1 : ℝ) : ℂ)).re :=
    (summable_abs_qMittagLefflerReal_term hq0 hq1 one_pos one_pos
      (by rw [abs_one, hrad]; norm_num)).of_abs
  have hpos : ∀ k : ℕ, 0 ≤ (1 : ℝ) ^ k / (qGamma (1 / 2) ((1 * (k : ℝ) + 1 : ℝ) : ℂ)).re :=
    fun k ↦ div_nonneg (by positivity)
      (qGamma_ofReal_re_pos hq0 hq1 (arg_pos one_pos one_pos k)).le
  have hge2 : (∑ k ∈ range 2, (1 : ℝ) ^ k / (qGamma (1 / 2) ((1 * (k : ℝ) + 1 : ℝ) : ℂ)).re) ≤
      qMittagLefflerReal (1 / 2) 1 1 1 := by
    rw [qMittagLefflerReal_def]
    exact hsum_r.sum_le_tsum (range 2) fun k _ ↦ hpos k
  have hqG1 : qGamma (1 / 2) ((1 * ((0 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = 1 := by
    simpa using qGamma_one hq0 hq1
  have hqG2 : qGamma (1 / 2) ((1 * ((1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = 1 := by
    have h2 : qGamma (1 / 2) (((1 + 1 : ℕ) : ℂ)) = qGammaNat (1 / 2 : ℂ) (1 + 1) :=
      qGamma_natCast_add_one hq0 hq1 1
    rw [show ((1 * ((1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = ((1 + 1 : ℕ) : ℂ) by push_cast; ring, h2,
      qGammaNat_succ, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_zero,
      QAnalogue.qInt_succ', QAnalogue.qInt_zero]
    norm_num
  have hsum2 :
      ∑ k ∈ range 2, (1 : ℝ) ^ k / (qGamma (1 / 2) ((1 * (k : ℝ) + 1 : ℝ) : ℂ)).re = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hqG1, hqG2]
    norm_num
  exact ⟨hsum_c, by linarith⟩

/-- Concrete sharpness witness at $q = 1/2$, $\alpha = \beta = 1$: the series diverges at
$z = 2 = (1 - 1/2)^{-1}$. -/
theorem not_summable_qMittagLeffler_witness_at_radius :
    ¬ Summable (qMittagLefflerTerm (1 / 2) 1 1 2) :=
  not_summable_qMittagLefflerTerm_of_le_norm (by norm_num) (by norm_num) one_pos 1 (by norm_num)

end Witnesses

end QCalculus
