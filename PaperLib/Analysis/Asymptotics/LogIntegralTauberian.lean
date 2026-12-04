module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Logarithmic-Integral Tauberian Theorems and Exceptional-Set Elimination

This module develops two complementary analytical tools in asymptotic analysis:

1. **Power-law Abelian and Tauberian theorems for the logarithmic integral**: for a function
   $n \colon \mathbb{R} \to \mathbb{R}$ monotone on $(0, \infty)$, define its logarithmic integral
   $N(r) = \int_1^r (n(t) / t)\,\mathrm{d}t$. For every exponent $p \in \mathbb{R}$ and limit
   $a \in \mathbb{R}$, we prove the Tauberian implication
   $$
     \lim_{r \to +\infty} \frac{N(r)}{r^p} = a
     \implies
     \lim_{r \to +\infty} \frac{n(r)}{r^p} = p a,
   $$
   and for $p > 0$ we prove the Abelian converse and exact equivalence
   $$
     \lim_{r \to +\infty} \frac{N(r)}{r^p} = a
     \iff
     \lim_{r \to +\infty} \frac{n(r)}{r^p} = p a,
   $$
   together with its quadratic ($p = 2$) specialization, positive power-law witnesses, and a
   non-monotone oscillatory counterexample $n(t) = t^2 \cos(t^2)$ showing that monotonicity is
   essential for the Tauberian direction.

2. **Finite-measure exceptional-set elimination for monotone asymptotic bounds**: if an inequality
   $f(r) \le g(r)$ between functions monotone on $(0, \infty)$ holds outside a set $E \subset
   \mathbb{R}$ of finite Lebesgue measure, then monotonicity eliminates the exceptional set at the
   cost of a uniform additive shift $M > 0$ ($f(r) \le g(r + M)$ and $f(r - M) \le g(r)$). Since
   $(r \pm M)^p / r^p \to 1$, this upgrades asymptotic lower and upper bounds holding outside
   finite-measure exceptional sets directly to unconditional power-law limits.

## Main declarations

- `Asymptotics.logIntegral`, `Asymptotics.logIntegral_def`, `Asymptotics.logIntegral_one`,
  `Asymptotics.logIntegral_zero`, `Asymptotics.logIntegral_congr_Icc`,
  `Asymptotics.logIntegral_const_mul`, `Asymptotics.logIntegral_add`:
  the logarithmic integral $N(r) = \int_1^r (n(t) / t)\,\mathrm{d}t$ and basic API.
- `MonotoneOn.intervalIntegrable_div_id`, `MonotoneOn.sub_logIntegral_eq`,
  `MonotoneOn.logIntegral_monotoneOn`, `MonotoneOn.logIntegral_nonneg`,
  `MonotoneOn.mul_log_le_sub_logIntegral`, `MonotoneOn.sub_logIntegral_le_mul_log`:
  interval integrability of $n(t) / t$, monotonicity of $N$, and two-sided monotone window bounds
  on $[c r, r]$ for $c \in (0, 1]$.
- `Asymptotics.tendsto_div_rpow_of_tendsto_logIntegral_div_rpow`,
  `Asymptotics.tendsto_div_sq_of_tendsto_logIntegral_div_sq`: general $p \in \mathbb{R}$ and
  quadratic ($p = 2$) logarithmic-integral Tauberian theorems.
- `Asymptotics.tendsto_logIntegral_div_rpow_of_tendsto_div_rpow`,
  `Asymptotics.tendsto_logIntegral_div_rpow_iff_tendsto_div_rpow`: converse Abelian theorem and
  exact Abelian–Tauberian equivalence for monotone functions with $p > 0$.
- `Asymptotics.exists_mem_Ioo_not_mem_of_volume_lt`,
  `Asymptotics.exists_shift_forall_le_of_not_mem_finite_volume`: finite-measure hole-finding and
  monotone shift elimination of exceptional sets.
- `Asymptotics.tendsto_div_rpow_of_eventually_le_outside_finite_volume`,
  `Asymptotics.tendsto_div_rpow_zero_of_eventually_le_outside_finite_volume`: unconditional
  power-law limits from $\varepsilon$-tight monotone bounds outside finite-measure sets.
- `Asymptotics.logIntegral_const_mul_rpow`,
  `Asymptotics.tendsto_logIntegral_div_rpow_const_mul_rpow`,
  `Asymptotics.tendsto_logIntegral_cos_sq_div_sq_zero`,
  `Asymptotics.not_tendsto_cos_sq_atTop`: positive power-law witness and non-monotone sharpness
  counterexample $n(t) = t^2 \cos(t^2)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Logarithmic Integral Definition and Monotone Window Bounds -/

namespace Asymptotics

/-- The logarithmic integral $N(r) = \int_1^r \frac{n(t)}{t}\,\mathrm{d}t$ of a real function
$n \colon \mathbb{R} \to \mathbb{R}$. -/
noncomputable def logIntegral (n : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..r, n t / t

/-- Defining identity of `Asymptotics.logIntegral`. -/
theorem logIntegral_def (n : ℝ → ℝ) (r : ℝ) :
    logIntegral n r = ∫ t in (1 : ℝ)..r, n t / t :=
  rfl

@[simp, grind =]
theorem logIntegral_one (n : ℝ → ℝ) : logIntegral n 1 = 0 := by
  rw [logIntegral_def, intervalIntegral.integral_same]

@[simp, grind =]
theorem logIntegral_zero (r : ℝ) : logIntegral (fun _ ↦ (0 : ℝ)) r = 0 := by
  simp only [logIntegral_def, zero_div, intervalIntegral.integral_zero]

/-- Congruence of `Asymptotics.logIntegral` on `[1, r]` for `1 ≤ r`. -/
theorem logIntegral_congr_Icc {n₁ n₂ : ℝ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ t ∈ Icc (1 : ℝ) r, n₁ t = n₂ t) :
    logIntegral n₁ r = logIntegral n₂ r := by
  rw [logIntegral_def, logIntegral_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hr] at ht
  rw [h t ht]

/-- Linearity of `Asymptotics.logIntegral` under scalar multiplication. -/
theorem logIntegral_const_mul (c : ℝ) (n : ℝ → ℝ) (r : ℝ) :
    logIntegral (fun t ↦ c * n t) r = c * logIntegral n r := by
  rw [logIntegral_def, logIntegral_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Additivity of `Asymptotics.logIntegral` for integrable integrands. -/
theorem logIntegral_add {n₁ n₂ : ℝ → ℝ} {r : ℝ}
    (h₁ : IntervalIntegrable (fun t ↦ n₁ t / t) volume 1 r)
    (h₂ : IntervalIntegrable (fun t ↦ n₂ t / t) volume 1 r) :
    logIntegral (fun t ↦ n₁ t + n₂ t) r = logIntegral n₁ r + logIntegral n₂ r := by
  rw [logIntegral_def, logIntegral_def, logIntegral_def, ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_congr fun t _ ↦ add_div (n₁ t) (n₂ t) t

end Asymptotics

/-- If $n \colon \mathbb{R} \to \mathbb{R}$ is monotone on $(0, \infty)$, then $t \mapsto n(t) / t$
is interval-integrable on $[a, b]$ for all $a, b > 0$. -/
theorem MonotoneOn.intervalIntegrable_div_id {n : ℝ → ℝ} (hn : MonotoneOn n (Ioi (0 : ℝ)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t ↦ n t / t) volume a b := by
  have hsub : uIcc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le (lt_min ha hb) ht.1
  have h1 : IntervalIntegrable n volume a b := (hn.mono hsub).intervalIntegrable
  have h2 : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc a b) :=
    continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (hsub ht)
  simpa only [div_eq_mul_inv] using h1.mul_continuousOn h2

/-- Interval-splitting identity for the logarithmic integral of a function monotone on
$(0, \infty)$: for $a, b > 0$, $N(b) - N(a) = \int_a^b (n(t) / t)\,\mathrm{d}t$. -/
theorem MonotoneOn.sub_logIntegral_eq {n : ℝ → ℝ} (hn : MonotoneOn n (Ioi (0 : ℝ)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Asymptotics.logIntegral n b - Asymptotics.logIntegral n a = ∫ t in a..b, n t / t := by
  rw [Asymptotics.logIntegral_def, Asymptotics.logIntegral_def, sub_eq_iff_eq_add',
    intervalIntegral.integral_add_adjacent_intervals
      (hn.intervalIntegrable_div_id zero_lt_one ha)
      (hn.intervalIntegrable_div_id ha hb)]

/-- If $n$ is monotone and nonnegative on $(0, \infty)$, then its logarithmic integral $N$ is
monotone on $(0, \infty)$. -/
theorem MonotoneOn.logIntegral_monotoneOn {n : ℝ → ℝ} (hn : MonotoneOn n (Ioi (0 : ℝ)))
    (hnonneg : ∀ t > 0, 0 ≤ n t) :
    MonotoneOn (Asymptotics.logIntegral n) (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have hdiff : 0 ≤ Asymptotics.logIntegral n b - Asymptotics.logIntegral n a := by
    rw [hn.sub_logIntegral_eq ha hb]
    exact intervalIntegral.integral_nonneg hab fun t ht ↦
      div_nonneg (hnonneg t (lt_of_lt_of_le ha ht.1)) (lt_of_lt_of_le ha ht.1).le
  linarith

/-- If $n$ is monotone and nonnegative on $(0, \infty)$, then $N(r) \ge 0$ for all $r \ge 1$. -/
theorem MonotoneOn.logIntegral_nonneg {n : ℝ → ℝ} (hn : MonotoneOn n (Ioi (0 : ℝ)))
    (hnonneg : ∀ t > 0, 0 ≤ n t) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ Asymptotics.logIntegral n r := by
  simpa only [Asymptotics.logIntegral_one] using
    hn.logIntegral_monotoneOn hnonneg zero_lt_one (lt_of_lt_of_le zero_lt_one hr) hr

private lemma integral_const_mul_inv_eq_mul_log_inv {c r a : ℝ} (hc0 : 0 < c) (hr : 0 < r) :
    ∫ t in (c * r)..r, a * t⁻¹ = a * Real.log c⁻¹ := by
  have hcr : 0 < c * r := mul_pos hc0 hr
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hcr hr]
  congr 1
  have : r / (c * r) = c⁻¹ := by field_simp
  rw [this]

private lemma intervalIntegrable_const_mul_inv {c r a : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hr : 0 < r) :
    IntervalIntegrable (fun t : ℝ ↦ a * t⁻¹) volume (c * r) r := by
  have hcr : 0 < c * r := mul_pos hc0 hr
  have hle : c * r ≤ r := by nlinarith
  refine ContinuousOn.intervalIntegrable ?_
  refine continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦ ?_)
  rw [uIcc_of_le hle] at ht
  exact ne_of_gt (lt_of_lt_of_le hcr ht.1)

/-- Lower monotone window bound for the logarithmic integral: if $n$ is monotone on $(0, \infty)$,
$c \in (0, 1)$, and $r > 0$, then $n(c r) \log(c^{-1}) \le N(r) - N(c r)$. -/
theorem MonotoneOn.mul_log_le_sub_logIntegral {n : ℝ → ℝ} (hn : MonotoneOn n (Ioi (0 : ℝ)))
    {c r : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hr : 0 < r) :
    n (c * r) * Real.log c⁻¹ ≤ Asymptotics.logIntegral n r - Asymptotics.logIntegral n (c * r) := by
  have hcr : 0 < c * r := mul_pos hc0 hr
  have hle : c * r ≤ r := by nlinarith
  rw [hn.sub_logIntegral_eq hcr hr, ← integral_const_mul_inv_eq_mul_log_inv hc0 hr]
  refine intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const_mul_inv hc0 hc1.le hr)
    (hn.intervalIntegrable_div_id hcr hr) fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le hcr ht.1
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hn hcr ht_pos ht.1) (inv_nonneg.mpr ht_pos.le)

/-- Upper monotone window bound for the logarithmic integral: if $n$ is monotone on $(0, \infty)$,
$c \in (0, 1)$, and $r > 0$, then $N(r) - N(c r) \le n(r) \log(c^{-1})$. -/
theorem MonotoneOn.sub_logIntegral_le_mul_log {n : ℝ → ℝ} (hn : MonotoneOn n (Ioi (0 : ℝ)))
    {c r : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hr : 0 < r) :
    Asymptotics.logIntegral n r - Asymptotics.logIntegral n (c * r) ≤ n r * Real.log c⁻¹ := by
  have hcr : 0 < c * r := mul_pos hc0 hr
  have hle : c * r ≤ r := by nlinarith
  rw [hn.sub_logIntegral_eq hcr hr, ← integral_const_mul_inv_eq_mul_log_inv hc0 hr]
  refine intervalIntegral.integral_mono_on hle
    (hn.intervalIntegrable_div_id hcr hr)
    (intervalIntegrable_const_mul_inv hc0 hc1.le hr) fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le hcr ht.1
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hn ht_pos hr ht.2) (inv_nonneg.mpr ht_pos.le)

namespace Asymptotics

/-! ### Power-Law Logarithmic-Integral Tauberian and Abelian Theorems -/

private lemma tendsto_one_sub_rpow_div_log_inv (p : ℝ) :
    Tendsto (fun c : ℝ ↦ (1 - c ^ p) / Real.log c⁻¹) (𝓝[<] 1) (𝓝 p) := by
  have hd_rpow : HasDerivAt (fun c : ℝ ↦ c ^ p) p 1 := by
    simpa only [Real.one_rpow, mul_one] using Real.hasDerivAt_rpow_const (p := p) (x := (1 : ℝ))
      (Or.inl one_ne_zero)
  have hd_log : HasDerivAt Real.log 1 1 := by
    simpa only [inv_one] using Real.hasDerivAt_log one_ne_zero
  have hslope_rpow : Tendsto (fun c : ℝ ↦ (c ^ p - 1) / (c - 1)) (𝓝[≠] 1) (𝓝 p) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd_rpow).congr fun c ↦ ?_
    simp only [slope_def_field, Real.one_rpow]
  have hslope_log : Tendsto (fun c : ℝ ↦ Real.log c / (c - 1)) (𝓝[≠] 1) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd_log).congr fun c ↦ ?_
    simp only [slope_def_field, Real.log_one, sub_zero]
  have hquot : Tendsto (fun c : ℝ ↦ ((c ^ p - 1) / (c - 1)) / (Real.log c / (c - 1)))
      (𝓝[≠] 1) (𝓝 (p / 1)) := hslope_rpow.div hslope_log one_ne_zero
  rw [div_one] at hquot
  have hsub : Iio (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := fun c hc ↦ ne_of_lt hc
  refine (hquot.mono_left (nhdsWithin_mono 1 hsub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hne : c - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hc)
  rw [Real.log_inv, div_div_div_cancel_right₀ hne, div_neg, ← neg_div, neg_sub]

private lemma tendsto_one_sub_rpow_div_rpow_mul_log_inv (p : ℝ) :
    Tendsto (fun c : ℝ ↦ (1 - c ^ p) / (c ^ p * Real.log c⁻¹)) (𝓝[<] 1) (𝓝 p) := by
  have h1 := tendsto_one_sub_rpow_div_log_inv p
  have h2 : Tendsto (fun c : ℝ ↦ c ^ p) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun c : ℝ ↦ c ^ p) 1 :=
      Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
    simpa only [Real.one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr fun c ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_div, mul_comm (Real.log c⁻¹)]

/-- General power-law logarithmic-integral Tauberian theorem: if $n \colon \mathbb{R} \to
\mathbb{R}$ is monotone on $(0, \infty)$, $p \in \mathbb{R}$, and $N(r) / r^p \to a$ as
$r \to +\infty$, then $n(r) / r^p \to p a$ as $r \to +\infty$. -/
theorem tendsto_div_rpow_of_tendsto_logIntegral_div_rpow {n : ℝ → ℝ}
    (hn : MonotoneOn n (Ioi (0 : ℝ))) {p a : ℝ}
    (hN : Tendsto (fun r : ℝ ↦ logIntegral n r / r ^ p) atTop (𝓝 a)) :
    Tendsto (fun r : ℝ ↦ n r / r ^ p) atTop (𝓝 (p * a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_hi : Tendsto (fun c : ℝ ↦ (1 - c ^ p) / (c ^ p * Real.log c⁻¹) * a)
      (𝓝[<] 1) (𝓝 (p * a)) :=
    (tendsto_one_sub_rpow_div_rpow_mul_log_inv p).mul_const a
  have hlim_lo : Tendsto (fun c : ℝ ↦ (1 - c ^ p) / Real.log c⁻¹ * a)
      (𝓝[<] 1) (𝓝 (p * a)) :=
    (tendsto_one_sub_rpow_div_log_inv p).mul_const a
  have hmem : ∀ᶠ c in 𝓝[<] (1 : ℝ),
      0 < c ∧ c < 1 ∧
      |(1 - c ^ p) / (c ^ p * Real.log c⁻¹) * a - p * a| < ε / 2 ∧
      |(1 - c ^ p) / Real.log c⁻¹ * a - p * a| < ε / 2 := by
    have h0 : ∀ᶠ c in 𝓝[<] (1 : ℝ), (0 : ℝ) < c :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    have h1 : ∀ᶠ c in 𝓝[<] (1 : ℝ), c < 1 := self_mem_nhdsWithin
    have h2 : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        |(1 - c ^ p) / (c ^ p * Real.log c⁻¹) * a - p * a| < ε / 2 := by
      simpa only [Real.dist_eq] using hlim_hi.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have h3 : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        |(1 - c ^ p) / Real.log c⁻¹ * a - p * a| < ε / 2 := by
      simpa only [Real.dist_eq] using hlim_lo.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    exact h0.and (h1.and (h2.and h3))
  obtain ⟨c, hc0, hc1, hhi_c, hlo_c⟩ := hmem.exists
  have hlog_pos : 0 < Real.log c⁻¹ := Real.log_pos ((one_lt_inv₀ hc0).mpr hc1)
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc0 p
  -- Upper bound quotient: `(N (r / c) - N r) / (r ^ p * log c⁻¹)` converges to
  -- `(1 - c ^ p) / (c ^ p * log c⁻¹) * a`.
  have hN_div_c : Tendsto (fun r : ℝ ↦ logIntegral n (r / c) / (r / c) ^ p) atTop (𝓝 a) :=
    hN.comp (tendsto_id.atTop_div_const hc0)
  have hupper_tendsto :
      Tendsto (fun r : ℝ ↦ (logIntegral n (r / c) - logIntegral n r) / (r ^ p * Real.log c⁻¹))
        atTop (𝓝 ((1 - c ^ p) / (c ^ p * Real.log c⁻¹) * a)) := by
    have hcomb : Tendsto (fun r : ℝ ↦
        ((logIntegral n (r / c) / (r / c) ^ p) / c ^ p - logIntegral n r / r ^ p) /
          Real.log c⁻¹)
        atTop (𝓝 ((a / c ^ p - a) / Real.log c⁻¹)) :=
      ((hN_div_c.div_const (c ^ p)).sub hN).div_const (Real.log c⁻¹)
    have hlim_eq : (a / c ^ p - a) / Real.log c⁻¹ =
        (1 - c ^ p) / (c ^ p * Real.log c⁻¹) * a := by
      field_simp [ne_of_gt hcp_pos, ne_of_gt hlog_pos]
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.div_rpow hr.le hc0.le]
    have hrp : r ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr p)
    field_simp [hrp, ne_of_gt hcp_pos, ne_of_gt hlog_pos]
  -- Lower bound quotient: `(N r - N (c * r)) / (r ^ p * log c⁻¹)` converges to
  -- `(1 - c ^ p) / log c⁻¹ * a`.
  have hN_mul_c : Tendsto (fun r : ℝ ↦ logIntegral n (c * r) / (c * r) ^ p) atTop (𝓝 a) :=
    hN.comp (tendsto_id.const_mul_atTop hc0)
  have hlower_tendsto :
      Tendsto (fun r : ℝ ↦ (logIntegral n r - logIntegral n (c * r)) / (r ^ p * Real.log c⁻¹))
        atTop (𝓝 ((1 - c ^ p) / Real.log c⁻¹ * a)) := by
    have hcomb : Tendsto (fun r : ℝ ↦
        (logIntegral n r / r ^ p - c ^ p * (logIntegral n (c * r) / (c * r) ^ p)) /
          Real.log c⁻¹)
        atTop (𝓝 ((a - c ^ p * a) / Real.log c⁻¹)) :=
      (hN.sub (hN_mul_c.const_mul (c ^ p))).div_const (Real.log c⁻¹)
    have hlim_eq : (a - c ^ p * a) / Real.log c⁻¹ = (1 - c ^ p) / Real.log c⁻¹ * a := by
      field_simp [ne_of_gt hlog_pos]
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.mul_rpow hc0.le hr.le]
    have hrp : r ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr p)
    field_simp [hrp, ne_of_gt hcp_pos, ne_of_gt hlog_pos]
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hupper_tendsto (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hlower_tendsto (ε / 2) (half_pos hε)
  refine ⟨max 1 (max R₁ R₂), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)
  have hr1 : R₁ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hr2 : R₂ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
  have hden_pos : 0 < r ^ p * Real.log c⁻¹ := mul_pos hrp_pos hlog_pos
  have hupper_n : n r / r ^ p ≤
      (logIntegral n (r / c) - logIntegral n r) / (r ^ p * Real.log c⁻¹) := by
    have hstep := hn.mul_log_le_sub_logIntegral hc0 hc1 (div_pos hr_pos hc0)
    have hmul : c * (r / c) = r := mul_div_cancel₀ r (ne_of_gt hc0)
    rw [hmul] at hstep
    rw [div_le_div_iff₀ hrp_pos hden_pos]
    nlinarith
  have hlower_n : (logIntegral n r - logIntegral n (c * r)) / (r ^ p * Real.log c⁻¹) ≤
      n r / r ^ p := by
    have hstep := hn.sub_logIntegral_le_mul_log hc0 hc1 hr_pos
    rw [div_le_div_iff₀ hden_pos hrp_pos]
    nlinarith
  have hu := hR₁ r hr1
  have hl := hR₂ r hr2
  rw [Real.dist_eq] at hu hl ⊢
  rw [abs_lt] at hu hl hhi_c hlo_c ⊢
  constructor <;> linarith

/-- Quadratic ($p = 2$) specialization of the logarithmic-integral Tauberian theorem: if
$n \colon \mathbb{R} \to \mathbb{R}$ is monotone on $(0, \infty)$ and $N(r) / r^2 \to a$ as
$r \to +\infty$, then $n(r) / r^2 \to 2 a$ as $r \to +\infty$. -/
theorem tendsto_div_sq_of_tendsto_logIntegral_div_sq {n : ℝ → ℝ}
    (hn : MonotoneOn n (Ioi (0 : ℝ))) {a : ℝ}
    (hN : Tendsto (fun r : ℝ ↦ logIntegral n r / r ^ 2) atTop (𝓝 a)) :
    Tendsto (fun r : ℝ ↦ n r / r ^ 2) atTop (𝓝 (2 * a)) := by
  have hN' : Tendsto (fun r : ℝ ↦ logIntegral n r / r ^ (2 : ℝ)) atTop (𝓝 a) := by
    simpa only [Real.rpow_two] using hN
  have h := tendsto_div_rpow_of_tendsto_logIntegral_div_rpow hn hN'
  simpa only [Real.rpow_two] using h

/-- Converse power-law Abelian theorem for the logarithmic integral: if
$n \colon \mathbb{R} \to \mathbb{R}$ is monotone on $(0, \infty)$, $p > 0$, and
$n(r) / r^p \to b$ as $r \to +\infty$, then $N(r) / r^p \to b / p$ as $r \to +\infty$. -/
theorem tendsto_logIntegral_div_rpow_of_tendsto_div_rpow {n : ℝ → ℝ}
    (hn : MonotoneOn n (Ioi (0 : ℝ))) {p b : ℝ} (hp : 0 < p)
    (hlim : Tendsto (fun r : ℝ ↦ n r / r ^ p) atTop (𝓝 b)) :
    Tendsto (fun r : ℝ ↦ logIntegral n r / r ^ p) atTop (𝓝 (b / p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim (ε * p / 2) (by positivity)
  let R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR0 : R₀ ≤ R := le_max_right _ _
  have hC_tendsto :
      Tendsto (fun r : ℝ ↦
          (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) / r ^ p)
        atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ p) atTop atTop := tendsto_rpow_atTop hp
    exact tendsto_const_nhds.div_atTop hpow
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hC_tendsto (ε / 2) (half_pos hε)
  refine ⟨max R R₁, fun r hr ↦ ?_⟩
  have hrR : R ≤ r := le_trans (le_max_left _ _) hr
  have hr1 : R₁ ≤ r := le_trans (le_max_right _ _) hr
  have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hrR
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
  have hsplit : logIntegral n r = logIntegral n R + ∫ t in R..r, n t / t := by
    rw [logIntegral_def, logIntegral_def,
      intervalIntegral.integral_add_adjacent_intervals
        (hn.intervalIntegrable_div_id zero_lt_one hR_pos)
        (hn.intervalIntegrable_div_id hR_pos hr_pos)]
  have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1)) volume R r := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (by
      rw [uIcc_of_le hrR] at ht
      exact ne_of_gt (lt_of_lt_of_le hR_pos ht.1))
  have hval_pow : ∫ t in R..r, t ^ (p - 1) = (r ^ p - R ^ p) / p := by
    have h := integral_rpow (a := R) (b := r) (r := p - 1) (Or.inl (by linarith))
    simpa only [sub_add_cancel] using h
  have hhi_int : ∫ t in R..r, n t / t ≤ (b + ε * p / 2) * ((r ^ p - R ^ p) / p) := by
    rw [← hval_pow, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hrR
      (hn.intervalIntegrable_div_id hR_pos hr_pos) (hint_pow.const_mul _) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht.1
    have ht_R0 : R₀ ≤ t := le_trans hR0 ht.1
    have hbd := hR₀ t ht_R0
    rw [Real.dist_eq, abs_lt] at hbd
    have hnt : n t ≤ (b + ε * p / 2) * t ^ p := by
      have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
      exact (div_le_iff₀ htp).mp (by linarith)
    have hpow_eq : t ^ p / t = t ^ (p - 1) := by
      rw [Real.rpow_sub ht_pos, Real.rpow_one]
    calc n t / t ≤ (b + ε * p / 2) * t ^ p / t :=
          div_le_div_of_nonneg_right hnt ht_pos.le
      _ = (b + ε * p / 2) * (t ^ p / t) := mul_div_assoc _ _ _
      _ = (b + ε * p / 2) * t ^ (p - 1) := by rw [hpow_eq]
  have hlo_int : (b - ε * p / 2) * ((r ^ p - R ^ p) / p) ≤ ∫ t in R..r, n t / t := by
    rw [← hval_pow, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hrR
      (hint_pow.const_mul _) (hn.intervalIntegrable_div_id hR_pos hr_pos) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht.1
    have ht_R0 : R₀ ≤ t := le_trans hR0 ht.1
    have hbd := hR₀ t ht_R0
    rw [Real.dist_eq, abs_lt] at hbd
    have hnt : (b - ε * p / 2) * t ^ p ≤ n t := by
      have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
      exact (le_div_iff₀ htp).mp (by linarith)
    have hpow_eq : t ^ p / t = t ^ (p - 1) := by
      rw [Real.rpow_sub ht_pos, Real.rpow_one]
    calc (b - ε * p / 2) * t ^ (p - 1) = (b - ε * p / 2) * (t ^ p / t) := by rw [hpow_eq]
      _ = (b - ε * p / 2) * t ^ p / t := (mul_div_assoc _ _ _).symm
      _ ≤ n t / t := div_le_div_of_nonneg_right hnt ht_pos.le
  have hC := hR₁ r hr1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hC
  have hRp_nonneg : 0 ≤ R ^ p := Real.rpow_nonneg hR_pos.le p
  have hεp_nonneg : 0 ≤ ε * p / 2 := by positivity
  have habs_NR : |logIntegral n R| ≥ logIntegral n R ∧ -|logIntegral n R| ≤ logIntegral n R :=
    ⟨le_abs_self _, neg_abs_le _⟩
  rw [Real.dist_eq, abs_lt, hsplit]
  have hdiff_hi : (logIntegral n R + ∫ t in R..r, n t / t) / r ^ p - b / p < ε := by
    have h1 : (b + ε * p / 2) * ((r ^ p - R ^ p) / p) =
        b / p * r ^ p + ε / 2 * r ^ p - (b + ε * p / 2) * R ^ p / p := by
      field_simp [ne_of_gt hp]
    have h2 : -(b + ε * p / 2) * R ^ p / p ≤ (|b| + ε * p / 2) * R ^ p / p := by
      have hneg : -(b + ε * p / 2) ≤ |b| + ε * p / 2 := by
        have := neg_le_abs b; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hneg hRp_nonneg) hp.le
    have h3 : logIntegral n R + ∫ t in R..r, n t / t ≤
        b / p * r ^ p + ε / 2 * r ^ p + (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) := by
      have h2' : -((b + ε * p / 2) * R ^ p / p) ≤ (|b| + ε * p / 2) * R ^ p / p := by
        simpa only [neg_mul, neg_div] using h2
      linarith
    have h4 : (logIntegral n R + ∫ t in R..r, n t / t) / r ^ p ≤
        b / p + ε / 2 + (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) / r ^ p := by
      rw [div_le_iff₀ hrp_pos]
      have h5 : (b / p + ε / 2 +
          (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) / r ^ p) * r ^ p =
          b / p * r ^ p + ε / 2 * r ^ p +
            (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) := by
        field_simp [ne_of_gt hrp_pos]
      linarith
    linarith
  have hdiff_lo : -ε < (logIntegral n R + ∫ t in R..r, n t / t) / r ^ p - b / p := by
    have h1 : (b - ε * p / 2) * ((r ^ p - R ^ p) / p) =
        b / p * r ^ p - ε / 2 * r ^ p - (b - ε * p / 2) * R ^ p / p := by
      field_simp [ne_of_gt hp]
    have h2 : (b - ε * p / 2) * R ^ p / p ≤ (|b| + ε * p / 2) * R ^ p / p := by
      have hpos : b - ε * p / 2 ≤ |b| + ε * p / 2 := by
        have := le_abs_self b; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpos hRp_nonneg) hp.le
    have h3 : b / p * r ^ p - ε / 2 * r ^ p -
        (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) ≤
        logIntegral n R + ∫ t in R..r, n t / t := by
      linarith
    have h4 : b / p - ε / 2 -
        (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) / r ^ p ≤
        (logIntegral n R + ∫ t in R..r, n t / t) / r ^ p := by
      rw [le_div_iff₀ hrp_pos]
      have h5 : (b / p - ε / 2 -
          (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) / r ^ p) * r ^ p =
          b / p * r ^ p - ε / 2 * r ^ p -
            (|logIntegral n R| + (|b| + ε * p / 2) * R ^ p / p) := by
        field_simp [ne_of_gt hrp_pos]
      linarith
    linarith
  exact ⟨hdiff_lo, hdiff_hi⟩

/-- Exact power-law Abelian–Tauberian equivalence for monotone functions: if
$n \colon \mathbb{R} \to \mathbb{R}$ is monotone on $(0, \infty)$ and $p > 0$, then
$N(r) / r^p \to a$ as $r \to +\infty$ if and only if $n(r) / r^p \to p a$ as $r \to +\infty$. -/
theorem tendsto_logIntegral_div_rpow_iff_tendsto_div_rpow {n : ℝ → ℝ}
    (hn : MonotoneOn n (Ioi (0 : ℝ))) {p a : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℝ ↦ logIntegral n r / r ^ p) atTop (𝓝 a) ↔
      Tendsto (fun r : ℝ ↦ n r / r ^ p) atTop (𝓝 (p * a)) := by
  refine ⟨tendsto_div_rpow_of_tendsto_logIntegral_div_rpow hn, fun h ↦ ?_⟩
  have h1 := tendsto_logIntegral_div_rpow_of_tendsto_div_rpow hn hp h
  rwa [mul_div_cancel_left₀ a (ne_of_gt hp)] at h1

/-! ### Finite-Measure Exceptional-Set Elimination for Monotone Asymptotic Bounds -/

/-- If a set $E \subset \mathbb{R}$ has Lebesgue measure strictly less than $L \ge 0$, then every
open interval $(r, r + L + 1)$ and every open interval $(r - L - 1, r)$ contains a point outside
$E$. -/
theorem exists_mem_Ioo_not_mem_of_volume_lt {E : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hE : volume E < ENNReal.ofReal L) (r : ℝ) :
    (∃ r' ∈ Ioo r (r + L + 1), r' ∉ E) ∧ (∃ r'' ∈ Ioo (r - L - 1) r, r'' ∉ E) := by
  have haux : ∀ a b : ℝ, L < b - a → ∃ x ∈ Ioo a b, x ∉ E := by
    intro a b hab
    by_contra h
    push Not at h
    have hsub : Ioo a b ⊆ E := fun x hx ↦ h x hx
    have hle : volume (Ioo a b) ≤ volume E := measure_mono hsub
    have hlt : ENNReal.ofReal L < volume (Ioo a b) := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hL hab)).mpr hab
    exact not_lt_of_ge hle (lt_trans hE hlt)
  exact ⟨haux r (r + L + 1) (by linarith), haux (r - L - 1) r (by linarith)⟩

/-- Monotone shift elimination of a finite-measure exceptional set: if $f, g$ are monotone on
$(0, \infty)$ and $f(r) \le g(r)$ for all $r \ge R_0 > 0$ outside a set $E \subset \mathbb{R}$ of
finite Lebesgue measure, then there exist $M > 0$ and $R_1 > 0$ such that $f(r) \le g(r + M)$ for
all $r \ge R_1$ and $f(r - M) \le g(r)$ for all $r \ge R_1 + M$. -/
theorem exists_shift_forall_le_of_not_mem_finite_volume {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Ioi (0 : ℝ))) (hg : MonotoneOn g (Ioi (0 : ℝ)))
    {E : Set ℝ} (hE : volume E < ⊤)
    (hle : ∃ R₀ > 0, ∀ r ≥ R₀, r ∉ E → f r ≤ g r) :
    ∃ M > 0, ∃ R₁ > 0,
      (∀ r ≥ R₁, f r ≤ g (r + M)) ∧ (∀ r ≥ R₁ + M, f (r - M) ≤ g r) := by
  obtain ⟨R₀, hR₀, hle⟩ := hle
  let L : ℝ := (volume E).toReal + 1
  have hL : 0 ≤ L := by positivity
  have hElt : volume E < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt hE)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp only [L]; linarith)
  refine ⟨L + 1, by positivity, R₀ + L + 1, by positivity, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨⟨r', hr'_mem, hr'_not⟩, _⟩ := exists_mem_Ioo_not_mem_of_volume_lt hL hElt r
    have hr_pos : 0 < r := by linarith
    have hr'_pos : 0 < r' := lt_trans hr_pos hr'_mem.1
    have hr'_R0 : R₀ ≤ r' := by linarith [hr'_mem.1]
    have hrM_pos : 0 < r + (L + 1) := by linarith
    calc f r ≤ f r' := hf hr_pos hr'_pos hr'_mem.1.le
      _ ≤ g r' := hle r' hr'_R0 hr'_not
      _ ≤ g (r + (L + 1)) := hg hr'_pos hrM_pos (by linarith [hr'_mem.2])
  · obtain ⟨_, ⟨r'', hr''_mem, hr''_not⟩⟩ := exists_mem_Ioo_not_mem_of_volume_lt hL hElt r
    have hsub_pos : 0 < r - (L + 1) := by linarith
    have hr''_pos : 0 < r'' := lt_of_lt_of_le hsub_pos (by linarith [hr''_mem.1])
    have hr_pos : 0 < r := lt_trans hr''_pos hr''_mem.2
    have hr''_R0 : R₀ ≤ r'' := by linarith [hr''_mem.1]
    calc f (r - (L + 1)) ≤ f r'' := hf hsub_pos hr''_pos (by linarith [hr''_mem.1])
      _ ≤ g r'' := hle r'' hr''_R0 hr''_not
      _ ≤ g r := hg hr''_pos hr_pos hr''_mem.2.le

private lemma tendsto_add_const_rpow_div_rpow (M p : ℝ) :
    Tendsto (fun r : ℝ ↦ (r + M) ^ p / r ^ p) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 + M / r) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h1
  have h2 : Tendsto (fun r : ℝ ↦ (1 + M / r) ^ p) atTop (𝓝 ((1 : ℝ) ^ p)) :=
    (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp h1
  rw [Real.one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-M))] with r hr
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hrM_pos : 0 < r + M := by linarith [lt_of_le_of_lt (le_max_right _ _) hr]
  rw [← Real.div_rpow hrM_pos.le hr_pos.le]
  congr 1
  field_simp [ne_of_gt hr_pos]

/-- Power-law limit transfer across finite-measure exceptional sets: if $f, g$ are monotone on
$(0, \infty)$, $p > 0$, $g(r) / r^p \to L$, $f(r) \le g(r) + C_0$ eventually, and for every
$\varepsilon > 0$ there is a finite-measure set $E$ and constants $C, R$ such that
$(1 - \varepsilon) g(r) - C \le f(r)$ for all $r \ge R$ outside $E$, then $f(r) / r^p \to L$. -/
theorem tendsto_div_rpow_of_eventually_le_outside_finite_volume {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Ioi (0 : ℝ))) (hg : MonotoneOn g (Ioi (0 : ℝ)))
    {p L : ℝ} (hp : 0 < p) (hg_lim : Tendsto (fun r : ℝ ↦ g r / r ^ p) atTop (𝓝 L))
    (hupper : ∃ C₀ R₀, ∀ r ≥ R₀, f r ≤ g r + C₀)
    (hlower : ∀ ε > 0, ∃ E : Set ℝ, volume E < ⊤ ∧
      ∃ C R, ∀ r ≥ R, r ∉ E → (1 - ε) * g r - C ≤ f r) :
    Tendsto (fun r : ℝ ↦ f r / r ^ p) atTop (𝓝 L) := by
  obtain ⟨C₀, R₀, hupper⟩ := hupper
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpow_top : Tendsto (fun r : ℝ ↦ r ^ p) atTop atTop := tendsto_rpow_atTop hp
  -- Upper bound via `g r / r ^ p + C₀ / r ^ p → L`.
  have hup_lim : Tendsto (fun r : ℝ ↦ g r / r ^ p + C₀ / r ^ p) atTop (𝓝 L) := by
    simpa only [add_zero] using hg_lim.add (tendsto_const_nhds.div_atTop hpow_top)
  obtain ⟨R_hi, hR_hi⟩ := Metric.tendsto_atTop.mp hup_lim δ hδ
  -- Choose `ε > 0` so small that `ε * |L| < δ / 2` and `ε < 1`.
  let ε : ℝ := min (1 / 2) (δ / (2 * (|L| + 1)))
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_mul : ε * |L| < δ / 2 := by
    have h1 : ε ≤ δ / (2 * (|L| + 1)) := min_le_right _ _
    have h2 : δ / (2 * (|L| + 1)) * |L| < δ / 2 := by
      have hden : 0 < 2 * (|L| + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden two_pos]
      nlinarith [abs_nonneg L]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (abs_nonneg L)) h2
  obtain ⟨E, hE, C, R_eps, hlow⟩ := hlower ε hε_pos
  -- Apply finite-measure shift elimination to `t ↦ (1 - ε) * g t - C` and `f`.
  have hmono_lhs : MonotoneOn (fun t ↦ (1 - ε) * g t - C) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hg hx hy hxy) (by linarith)) C
  have hlow' : ∃ R' > 0, ∀ r ≥ R', r ∉ E → (1 - ε) * g r - C ≤ f r :=
    ⟨max 1 R_eps, by positivity, fun r hr hnot ↦ hlow r (le_trans (le_max_right _ _) hr) hnot⟩
  obtain ⟨M, hM, R₁, hR₁, _, hshift⟩ :=
    exists_shift_forall_le_of_not_mem_finite_volume hmono_lhs hf hE hlow'
  -- Compute the limit of `((1 - ε) * g (r - M) - C) / r ^ p`.
  have hg_shift : Tendsto (fun r : ℝ ↦ g (r - M) / (r - M) ^ p) atTop (𝓝 L) :=
    hg_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun r : ℝ ↦ (r - M) ^ p / r ^ p) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg] using tendsto_add_const_rpow_div_rpow (-M) p
  have hlow_lim :
      Tendsto (fun r : ℝ ↦ ((1 - ε) * g (r - M) - C) / r ^ p) atTop (𝓝 ((1 - ε) * L)) := by
    have h1 : Tendsto
        (fun r : ℝ ↦ (1 - ε) * ((g (r - M) / (r - M) ^ p) * ((r - M) ^ p / r ^ p)) - C / r ^ p)
        atTop (𝓝 ((1 - ε) * (L * 1) - 0)) :=
      ((hg_shift.mul hratio).const_mul (1 - ε)).sub (tendsto_const_nhds.div_atTop hpow_top)
    rw [mul_one, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 M)] with r hr
    have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hrM_pos : 0 < r - M := sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) hr)
    have hrp : r ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr_pos p)
    have hrMp : (r - M) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hrM_pos p)
    field_simp [hrp, hrMp]
  obtain ⟨R_lo, hR_lo⟩ := Metric.tendsto_atTop.mp hlow_lim (δ / 2) (half_pos hδ)
  refine ⟨max (max 1 R₀) (max R_hi (max (R₁ + M) R_lo)), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr))
  have hrR0 : R₀ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hr_hi : R_hi ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hr_sh : R₁ + M ≤ r :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
  have hr_lo : R_lo ≤ r :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
  have hfr_hi : f r / r ^ p ≤ g r / r ^ p + C₀ / r ^ p := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hupper r hrR0) hrp_pos.le
  have hfr_lo : ((1 - ε) * g (r - M) - C) / r ^ p ≤ f r / r ^ p :=
    div_le_div_of_nonneg_right (hshift r hr_sh) hrp_pos.le
  have hhi_bd := hR_hi r hr_hi
  have hlo_bd := hR_lo r hr_lo
  rw [Real.dist_eq] at hhi_bd hlo_bd ⊢
  rw [abs_lt] at hhi_bd hlo_bd ⊢
  have hL_diff : -ε * |L| ≤ (1 - ε) * L - L := by
    have : (1 - ε) * L - L = -(ε * L) := by ring
    rw [this]
    have := le_abs_self L
    nlinarith
  constructor <;> linarith

/-- Zero-limit transfer across finite-measure exceptional sets: if $f, g$ are monotone on
$(0, \infty)$, $p > 0$, $g(r) / r^p \to L$, $0 \le f(r)$ for all $r > 0$, and for every
$\varepsilon > 0$ there is a finite-measure set $E$ and constants $C, R$ such that
$f(r) \le \varepsilon g(r) + C$ for all $r \ge R$ outside $E$, then $f(r) / r^p \to 0$. -/
theorem tendsto_div_rpow_zero_of_eventually_le_outside_finite_volume {f g : ℝ → ℝ}
    (hf : MonotoneOn f (Ioi (0 : ℝ))) (hg : MonotoneOn g (Ioi (0 : ℝ)))
    {p L : ℝ} (hp : 0 < p) (hg_lim : Tendsto (fun r : ℝ ↦ g r / r ^ p) atTop (𝓝 L))
    (hf_nonneg : ∀ r > 0, 0 ≤ f r)
    (hupper : ∀ ε > 0, ∃ E : Set ℝ, volume E < ⊤ ∧
      ∃ C R, ∀ r ≥ R, r ∉ E → f r ≤ ε * g r + C) :
    Tendsto (fun r : ℝ ↦ f r / r ^ p) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpow_top : Tendsto (fun r : ℝ ↦ r ^ p) atTop atTop := tendsto_rpow_atTop hp
  let ε : ℝ := δ / (2 * (|L| + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_mul : ε * |L| < δ / 2 := by
    have hden : 0 < 2 * (|L| + 1) := by positivity
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden two_pos]
    nlinarith [abs_nonneg L]
  obtain ⟨E, hE, C, R_eps, hup⟩ := hupper ε hε_pos
  have hmono_rhs : MonotoneOn (fun t ↦ ε * g t + C) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hg hx hy hxy) hε_pos.le) C
  have hup' : ∃ R' > 0, ∀ r ≥ R', r ∉ E → f r ≤ ε * g r + C :=
    ⟨max 1 R_eps, by positivity, fun r hr hnot ↦ hup r (le_trans (le_max_right _ _) hr) hnot⟩
  obtain ⟨M, hM, R₁, hR₁, hshift, _⟩ :=
    exists_shift_forall_le_of_not_mem_finite_volume hf hmono_rhs hE hup'
  have hg_shift : Tendsto (fun r : ℝ ↦ g (r + M) / (r + M) ^ p) atTop (𝓝 L) :=
    hg_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun r : ℝ ↦ (r + M) ^ p / r ^ p) atTop (𝓝 1) :=
    tendsto_add_const_rpow_div_rpow M p
  have hup_lim :
      Tendsto (fun r : ℝ ↦ (ε * g (r + M) + C) / r ^ p) atTop (𝓝 (ε * L)) := by
    have h1 : Tendsto
        (fun r : ℝ ↦ ε * ((g (r + M) / (r + M) ^ p) * ((r + M) ^ p / r ^ p)) + C / r ^ p)
        atTop (𝓝 (ε * (L * 1) + 0)) :=
      ((hg_shift.mul hratio).const_mul ε).add (tendsto_const_nhds.div_atTop hpow_top)
    rw [mul_one, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrM_pos : 0 < r + M := by linarith
    have hrp : r ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr p)
    have hrMp : (r + M) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hrM_pos p)
    field_simp [hrp, hrMp]
  obtain ⟨R_hi, hR_hi⟩ := Metric.tendsto_atTop.mp hup_lim (δ / 2) (half_pos hδ)
  refine ⟨max 1 (max R₁ R_hi), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hr)
  have hr1 : R₁ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hr_hi : R_hi ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
  have hfr_nonneg : 0 ≤ f r / r ^ p := div_nonneg (hf_nonneg r hr_pos) hrp_pos.le
  have hfr_hi : f r / r ^ p ≤ (ε * g (r + M) + C) / r ^ p :=
    div_le_div_of_nonneg_right (hshift r hr1) hrp_pos.le
  have hhi_bd := hR_hi r hr_hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfr_nonneg]
  rw [Real.dist_eq, abs_lt] at hhi_bd
  have hεL : ε * L ≤ ε * |L| := mul_le_mul_of_nonneg_left (le_abs_self L) hε_pos.le
  linarith

/-! ### Positive Power-Law Witness and Non-Monotone Sharpness Counterexample -/

/-- Exact positive witness for the power-law logarithmic-integral Tauberian theorem: for $p > 0$
and $r > 0$, the logarithmic integral of $n(t) = p a t^p$ equals $a (r^p - 1)$. -/
theorem logIntegral_const_mul_rpow {p a r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    logIntegral (fun t : ℝ ↦ p * a * t ^ p) r = a * (r ^ p - 1) := by
  rw [logIntegral_def]
  have hcongr : ∫ t in (1 : ℝ)..r, p * a * t ^ p / t =
      (p * a) * ∫ t in (1 : ℝ)..r, t ^ (p - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one hr) ht.1
    rw [mul_div_assoc, Real.rpow_sub ht_pos, Real.rpow_one]
  rw [hcongr]
  have hval := integral_rpow (a := (1 : ℝ)) (b := r) (r := p - 1) (Or.inl (by linarith))
  simp only [sub_add_cancel, Real.one_rpow] at hval
  rw [hval]
  field_simp [ne_of_gt hp]

/-- Positive non-vacuity witness: for $p > 0$ and $a \ge 0$, $n(t) = p a t^p$ is monotone on
$(0, \infty)$ and satisfies both $N(r) / r^p \to a$ and $n(r) / r^p \to p a$. -/
theorem tendsto_logIntegral_div_rpow_const_mul_rpow {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) :
    MonotoneOn (fun t : ℝ ↦ p * a * t ^ p) (Ioi (0 : ℝ)) ∧
      Tendsto (fun r : ℝ ↦ logIntegral (fun t : ℝ ↦ p * a * t ^ p) r / r ^ p) atTop (𝓝 a) ∧
      Tendsto (fun r : ℝ ↦ (p * a * r ^ p) / r ^ p) atTop (𝓝 (p * a)) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ p * a * t ^ p) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy hp.le) (mul_nonneg hp.le ha)
  have hlim_n : Tendsto (fun r : ℝ ↦ (p * a * r ^ p) / r ^ p) atTop (𝓝 (p * a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (mul_div_cancel_right₀ (p * a) (ne_of_gt (Real.rpow_pos_of_pos hr p))).symm
  exact ⟨hmono, (tendsto_logIntegral_div_rpow_iff_tendsto_div_rpow hmono hp).mpr hlim_n, hlim_n⟩

/-- Sharpness counterexample (part 1): for the non-monotone oscillatory function
$n(t) = t^2 \cos(t^2)$, we have $N(r) = (\sin(r^2) - \sin 1) / 2$ for all $r > 0$, so
$N(r) / r^2 \to 0$ as $r \to +\infty$. -/
theorem tendsto_logIntegral_cos_sq_div_sq_zero :
    Tendsto (fun r : ℝ ↦ logIntegral (fun t : ℝ ↦ t ^ 2 * Real.cos (t ^ 2)) r / r ^ 2)
      atTop (𝓝 0) := by
  have hval : ∀ r : ℝ, 0 < r →
      logIntegral (fun t : ℝ ↦ t ^ 2 * Real.cos (t ^ 2)) r =
        (Real.sin (r ^ 2) - Real.sin 1) / 2 := by
    intro r hr
    rw [logIntegral_def]
    have hcongr : ∫ t in (1 : ℝ)..r, t ^ 2 * Real.cos (t ^ 2) / t =
        ∫ t in (1 : ℝ)..r, t * Real.cos (t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_min zero_lt_one hr) ht.1)
      field_simp [ht_ne]
    rw [hcongr]
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) r,
        HasDerivAt (fun x : ℝ ↦ Real.sin (x ^ 2) / 2) (t * Real.cos (t ^ 2)) t := by
      intro t _
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 t
      have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (x ^ 2)) (Real.cos (t ^ 2) * (2 * t)) t :=
        hsq.sin
      have hdiv := hsin.div_const 2
      convert hdiv using 1
      ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.cos (t ^ 2)) volume 1 r :=
      (continuous_id.mul (Real.continuous_cos.comp (continuous_pow 2))).intervalIntegrable 1 r
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa only [one_pow, sub_div] using hftc
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop := by
    simpa only [Real.rpow_two] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)
  have hbd : Tendsto (fun r : ℝ ↦ (1 : ℝ) / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  refine squeeze_zero_norm' ?_ hbd
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [hval r hr, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hr)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h1 : |Real.sin (r ^ 2) - Real.sin 1| ≤ 2 := by
    calc |Real.sin (r ^ 2) - Real.sin 1| ≤ |Real.sin (r ^ 2)| + |Real.sin 1| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  linarith

/-- Sharpness counterexample (part 2): for $n(t) = t^2 \cos(t^2)$, the ratio
$n(r) / r^2 = \cos(r^2)$ has no limit as $r \to +\infty$, showing that monotonicity in
`Asymptotics.tendsto_div_rpow_of_tendsto_logIntegral_div_rpow` is essential. -/
theorem not_tendsto_cos_sq_atTop :
    ∀ L : ℝ, ¬ Tendsto (fun r : ℝ ↦ (r ^ 2 * Real.cos (r ^ 2)) / r ^ 2) atTop (𝓝 L) := by
  intro L hL
  have hcos : Tendsto (fun r : ℝ ↦ Real.cos (r ^ 2)) atTop (𝓝 L) := by
    refine hL.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_div_cancel_left₀ (Real.cos (r ^ 2)) (ne_of_gt (sq_pos_of_pos hr))
  -- Along `r_k = √(2 k π)` we get `cos(r_k^2) = 1`; along `s_k = √((2 k + 1) π)` we get `-1`.
  have heven : Tendsto (fun k : ℕ ↦ Real.sqrt (2 * (k : ℝ) * Real.pi)) atTop atTop := by
    have hlin : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) * Real.pi) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
      exact h1.congr fun k ↦ by ring
    exact Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hlin (max B 0 ^ 2)
      refine ⟨N, fun k hk ↦ ?_⟩
      exact le_trans (le_max_left B 0) ((Real.le_sqrt (le_max_right B 0) (by positivity)).mpr
        (hN k hk))
  have hodd : Tendsto (fun k : ℕ ↦ Real.sqrt ((2 * (k : ℝ) + 1) * Real.pi)) atTop atTop := by
    have hlin : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * Real.pi) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi) + Real.pi) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds
      exact h1.congr fun k ↦ by ring
    exact Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hlin (max B 0 ^ 2)
      refine ⟨N, fun k hk ↦ ?_⟩
      exact le_trans (le_max_left B 0) ((Real.le_sqrt (le_max_right B 0) (by positivity)).mpr
        (hN k hk))
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) := by
    refine (hcos.comp heven).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (by positivity)]
    have : 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_nat_mul_two_pi]
  have h2 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 L) := by
    refine (hcos.comp hodd).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (by positivity)]
    have : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hL1 : (1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds h1
  have hL2 : (-1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds h2
  linarith

end Asymptotics
