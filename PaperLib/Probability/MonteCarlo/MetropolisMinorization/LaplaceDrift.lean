module

public import PaperLib.Probability.MonteCarlo.MetropolisMinorization.RandomWalk

import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Laplace Random-Walk Exponential Moments and Foster–Lyapunov Drift

This module develops exact piecewise exponential moments, strict drift multiplier bounds, global
Foster–Lyapunov exponential drift, and continuum non-uniformity witnesses for uniform-interval
random-walk Metropolis kernels targeting two-sided Laplace densities on $\mathbb{R}$:

1. **Laplace target density and drift multiplier**: `ProbabilityTheory.laplaceUnnormDensity`,
   `ProbabilityTheory.laplaceDriftMultiplier`, identification with
   `TauCeti.Probability.laplaceMeasure`, exponential target moments, and strict contraction
   $0 < c_{\beta, s, \delta} < 1$ for $0 < s < \beta$ and $\delta > 0$.
2. **Exact piecewise exponential moments and global Foster–Lyapunov drift**: closed-form one-step
   moments on $|x| \ge \delta$, $\delta / 2 \le |x| \le \delta$, and $|x| \le \delta / 2$, global
   Foster–Lyapunov inequality, and concrete two-step minorization and non-Doeblin witnesses.

## Main declarations

* `ProbabilityTheory.laplaceUnnormDensity`, `ProbabilityTheory.laplaceDriftMultiplier`,
  `ProbabilityTheory.normalizedDensityMeasure_laplaceUnnormDensity`,
  `ProbabilityTheory.integral_exp_abs_normalizedDensityMeasure_laplaceUnnormDensity`,
  `ProbabilityTheory.laplaceDriftMultiplier_pos`,
  `ProbabilityTheory.laplaceDriftMultiplier_lt_one`.
* `ProbabilityTheory.integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_of_ge`,
  `ProbabilityTheory.integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_of_mem_Icc_half`,
  `ProbabilityTheory.integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_of_abs_le_half`,
  `ProbabilityTheory.integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_le`.
* `ProbabilityTheory.rwMetropolisKernel_laplace_two_sq_real_ge`,
  `ProbabilityTheory.not_hasPosDoeblinMinorization_rwMetropolisKernel_laplace_two_pow`,
  `ProbabilityTheory.exists_isMarkovKernel_not_hasPosDoeblinMinorization_real`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-- For rate $\beta \in \mathbb{R}$, the *unnormalized two-sided Laplace density* on $\mathbb{R}$
is $p^{\mathrm{Lap}}_\beta(x) = \mathrm{ofReal}(\exp(-\beta |x|))$. -/
noncomputable def laplaceUnnormDensity (β : ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * |x|))

/-- Definitional unfolding of `ProbabilityTheory.laplaceUnnormDensity`. -/
theorem laplaceUnnormDensity_def (β x : ℝ) :
    laplaceUnnormDensity β x = ENNReal.ofReal (Real.exp (-β * |x|)) := rfl

/-- Evenness of `ProbabilityTheory.laplaceUnnormDensity`:
$p^{\mathrm{Lap}}_\beta(-x) = p^{\mathrm{Lap}}_\beta(x)$. -/
@[simp, grind =]
theorem laplaceUnnormDensity_neg (β x : ℝ) :
    laplaceUnnormDensity β (-x) = laplaceUnnormDensity β x := by simp [laplaceUnnormDensity_def]

/-- At the origin $x = 0$, `ProbabilityTheory.laplaceUnnormDensity` equals $1$. -/
@[simp, grind =]
theorem laplaceUnnormDensity_zero_right (β : ℝ) : laplaceUnnormDensity β 0 = 1 := by
  simp [laplaceUnnormDensity_def]

/-- At rate $\beta = 0$, `ProbabilityTheory.laplaceUnnormDensity` is identically $1$. -/
@[simp, grind =]
theorem laplaceUnnormDensity_zero_left (x : ℝ) : laplaceUnnormDensity 0 x = 1 := by
  simp [laplaceUnnormDensity_def]

/-- `ProbabilityTheory.laplaceUnnormDensity` is nonzero everywhere. -/
theorem laplaceUnnormDensity_ne_zero (β x : ℝ) : laplaceUnnormDensity β x ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)

/-- `ProbabilityTheory.laplaceUnnormDensity` is finite everywhere. -/
theorem laplaceUnnormDensity_ne_top (β x : ℝ) : laplaceUnnormDensity β x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Borel measurability of `ProbabilityTheory.laplaceUnnormDensity`. -/
theorem measurable_laplaceUnnormDensity (β : ℝ) : Measurable (laplaceUnnormDensity β) := by
  rw [show laplaceUnnormDensity β = fun x ↦ ENNReal.ofReal (Real.exp (-β * |x|)) from
    funext (laplaceUnnormDensity_def β)]
  fun_prop

/-- Real-valued symmetric target-ratio acceptance probability for
`ProbabilityTheory.laplaceUnnormDensity`. -/
theorem toReal_targetRatioAcceptProb_laplaceUnnormDensity (β x y : ℝ) :
    (targetRatioAcceptProb (laplaceUnnormDensity β) x y).toReal =
      min 1 (Real.exp (β * (|x| - |y|))) := by
  rw [targetRatioAcceptProb_of_ne_zero (laplaceUnnormDensity_ne_zero β x),
    laplaceUnnormDensity_def, laplaceUnnormDensity_def,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub,
    show -β * |y| - -β * |x| = β * (|x| - |y|) by ring, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min zero_le_one (Real.exp_pos _).le)]

/-- For target rate $\beta \in \mathbb{R}$, exponential moment parameter $s \in \mathbb{R}$, and
step half-width $\delta \in \mathbb{R}$, the *Laplace random-walk exponential drift multiplier*
is $c_{\beta, s, \delta} = \frac{1}{2} - \frac{1 - e^{-\beta\delta}}{2\beta\delta} + \frac{1 -
e^{-s\delta}}{2 s \delta} + \frac{1 - e^{-(\beta - s)\delta}}{2(\beta - s)\delta}$. -/
noncomputable def laplaceDriftMultiplier (β s δ : ℝ) : ℝ :=
  1 / 2 - (1 - Real.exp (-β * δ)) / (2 * β * δ) +
    (1 - Real.exp (-s * δ)) / (2 * s * δ) + (1 - Real.exp (-(β - s) * δ)) / (2 * (β - s) * δ)

/-- Definitional unfolding of `ProbabilityTheory.laplaceDriftMultiplier`. -/
@[grind =]
theorem laplaceDriftMultiplier_def (β s δ : ℝ) :
    laplaceDriftMultiplier β s δ =
      1 / 2 - (1 - Real.exp (-β * δ)) / (2 * β * δ) +
        (1 - Real.exp (-s * δ)) / (2 * s * δ) +
        (1 - Real.exp (-(β - s) * δ)) / (2 * (β - s) * δ) := rfl

/-- At step half-width $\delta = 0$, `ProbabilityTheory.laplaceDriftMultiplier` evaluates to
$1 / 2$. -/
@[simp, grind =]
theorem laplaceDriftMultiplier_zero_right (β s : ℝ) : laplaceDriftMultiplier β s 0 = 1 / 2 := by
  simp [laplaceDriftMultiplier_def]

/-- At moment parameter $s = 0$, `ProbabilityTheory.laplaceDriftMultiplier` evaluates to $1 / 2$.
-/
@[simp, grind =]
theorem laplaceDriftMultiplier_zero_mid (β δ : ℝ) : laplaceDriftMultiplier β 0 δ = 1 / 2 := by
  simp [laplaceDriftMultiplier_def]

/-- When $s = \beta$, `ProbabilityTheory.laplaceDriftMultiplier` evaluates to $1 / 2$. -/
@[simp, grind =]
theorem laplaceDriftMultiplier_self (s δ : ℝ) : laplaceDriftMultiplier s s δ = 1 / 2 := by
  simp [laplaceDriftMultiplier_def]

/-- Symmetry $c_{\beta, \beta - s, \delta} = c_{\beta, s, \delta}$ of
`ProbabilityTheory.laplaceDriftMultiplier`. -/
theorem laplaceDriftMultiplier_sub_self (β s δ : ℝ) :
    laplaceDriftMultiplier β (β - s) δ = laplaceDriftMultiplier β s δ := by
  rw [laplaceDriftMultiplier_def, laplaceDriftMultiplier_def]; ring_nf

/-- Whenever $\beta > 0$, normalizing `ProbabilityTheory.laplaceUnnormDensity β` against Lebesgue
measure on $\mathbb{R}$ recovers `TauCeti.Probability.laplaceMeasure 0 β⁻¹`. -/
theorem normalizedDensityMeasure_laplaceUnnormDensity {β : ℝ} (hβ : 0 < β) :
    normalizedDensityMeasure volume (laplaceUnnormDensity β) =
      TauCeti.Probability.laplaceMeasure 0 β⁻¹ := by
  have heq : laplaceUnnormDensity β =
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-|x - 0| / β⁻¹)) := by
    ext x; rw [laplaceUnnormDensity_def, sub_zero, div_inv_eq_mul]; ring_nf
  rw [heq]; exact normalizedDensityMeasure_exp_neg_abs_eq_laplaceMeasure 0 (inv_pos.mpr hβ)

private lemma laplacePDFReal_smul_exp_abs {β s : ℝ} (hβ : 0 < β) (hs : s < β) :
    (fun y : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 β⁻¹ y • Real.exp (s * |y|)) =
      fun y ↦ (β / (β - s)) * TauCeti.Probability.laplacePDFReal 0 (β - s)⁻¹ y := by
  have hβs : 0 < β - s := sub_pos.mpr hs
  ext y
  rw [smul_eq_mul, TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hβ),
    TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hβs), sub_zero, div_inv_eq_mul,
    div_inv_eq_mul, mul_assoc, ← Real.exp_add, show -|y| * β + s * |y| = -|y| * (β - s) by ring]
  field_simp

/-- Whenever $\beta > 0$ and $s < \beta$, $x \mapsto \exp(s |x|)$ is Bochner integrable against
`normalizedDensityMeasure volume (laplaceUnnormDensity β)`. -/
theorem integrable_exp_abs_normalizedDensityMeasure_laplaceUnnormDensity {β s : ℝ} (hβ : 0 < β)
    (hs : s < β) : Integrable (fun x : ℝ ↦ Real.exp (s * |x|))
      (normalizedDensityMeasure volume (laplaceUnnormDensity β)) := by
  rw [normalizedDensityMeasure_laplaceUnnormDensity hβ,
    TauCeti.Probability.integrable_laplaceMeasure_iff, laplacePDFReal_smul_exp_abs hβ hs]
  exact (TauCeti.Probability.integrable_laplacePDFReal 0).const_mul _

/-- Exponential absolute moment of the normalized two-sided Laplace target: whenever $\beta > 0$
and $s < \beta$, $\int_{\mathbb{R}} e^{s |x|}\,\pi_\beta(\mathrm{d}x) = \beta / (\beta - s)$. -/
theorem integral_exp_abs_normalizedDensityMeasure_laplaceUnnormDensity {β s : ℝ} (hβ : 0 < β)
    (hs : s < β) :
    ∫ x, Real.exp (s * |x|) ∂(normalizedDensityMeasure volume (laplaceUnnormDensity β)) =
      β / (β - s) := by
  rw [normalizedDensityMeasure_laplaceUnnormDensity hβ,
    TauCeti.Probability.integral_laplaceMeasure_eq, laplacePDFReal_smul_exp_abs hβ hs,
    integral_const_mul,
    TauCeti.Probability.integral_laplacePDFReal (inv_pos.mpr (sub_pos.mpr hs)) 0, mul_one]

private lemma intervalIntegral_exp_add_mul (c r a b : ℝ) (hr : r ≠ 0) :
    ∫ y in a..b, Real.exp (c + r * y) =
      (Real.exp (c + r * b) - Real.exp (c + r * a)) / r := by
  rw [intervalIntegral.integral_comp_add_mul Real.exp hr c, integral_exp, smul_eq_mul,
    inv_mul_eq_div]

private lemma intervalIntegral_exp_mul (r a b : ℝ) (hr : r ≠ 0) :
    ∫ y in a..b, Real.exp (r * y) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hr, integral_exp, smul_eq_mul,
    inv_mul_eq_div]

/-- Strict positivity $0 < c_{\beta, s, \delta}$ whenever $0 < s < \beta$ and $\delta > 0$. -/
theorem laplaceDriftMultiplier_pos {β s δ : ℝ} (hs₀ : 0 < s) (hsβ : s < β) (hδ : 0 < δ) :
    0 < laplaceDriftMultiplier β s δ := by
  have hβ : 0 < β := hs₀.trans hsβ
  have hβs : 0 < β - s := sub_pos.mpr hsβ
  have hexp : 1 - Real.exp (-β * δ) ≤ β * δ := by linarith [Real.add_one_le_exp (-β * δ)]
  have h1 : (1 - Real.exp (-β * δ)) / (2 * β * δ) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right hexp (by positivity)).trans_eq (by field_simp)
  have h2 : 0 < (1 - Real.exp (-s * δ)) / (2 * s * δ) :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) (by positivity)
  have h3 : 0 < (1 - Real.exp (-(β - s) * δ)) / (2 * (β - s) * δ) :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) (by positivity)
  rw [laplaceDriftMultiplier_def]; linarith

/-- Strict contraction $c_{\beta, s, \delta} < 1$ whenever $0 < s < \beta$ and $\delta > 0$. -/
theorem laplaceDriftMultiplier_lt_one {β s δ : ℝ} (hs₀ : 0 < s) (hsβ : s < β) (hδ : 0 < δ) :
    laplaceDriftMultiplier β s δ < 1 := by
  set a := s * δ; set b := (β - s) * δ
  have ha : 0 < a := mul_pos hs₀ hδ
  have hb : 0 < b := mul_pos (sub_pos.mpr hsβ) hδ
  have hab : 0 < a + b := add_pos ha hb
  let g : ℝ → ℝ := fun u ↦ (1 - Real.exp (-a * u)) * (1 - Real.exp (-b * u))
  have hg_cont : Continuous g := by fun_prop
  have hg_eq : ∀ u : ℝ, g u =
      (1 - Real.exp (-a * u)) + (Real.exp (-(a + b) * u) - Real.exp (-b * u)) := fun u ↦ by
    dsimp only [g]
    have hexp : Real.exp (-a * u) * Real.exp (-b * u) = Real.exp (-(a + b) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination hexp
  have hint_val : ∫ u in (0 : ℝ)..1, g u = 2 * (1 - laplaceDriftMultiplier β s δ) := by
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const,
      intervalIntegral_exp_mul (-a) 0 1 (neg_ne_zero.mpr ha.ne'),
      intervalIntegral_exp_mul (-(a + b)) 0 1 (neg_ne_zero.mpr hab.ne'),
      intervalIntegral_exp_mul (-b) 0 1 (neg_ne_zero.mpr hb.ne'), laplaceDriftMultiplier_def]
    simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul, sub_zero]
    rw [show a + b = β * δ by dsimp only [a, b]; ring]; dsimp only [a, b]
    have : s * δ ≠ 0 := ha.ne'; have : (β - s) * δ ≠ 0 := hb.ne'
    have : β * δ ≠ 0 := by linarith
    field_simp; ring
  have hint_left : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), g u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])))
  let m0 : ℝ := (1 - Real.exp (-a / 2)) * (1 - Real.exp (-b / 2))
  have hm0_pos : 0 < m0 := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hint_right : m0 / 2 ≤ ∫ u in (1 / 2 : ℝ)..1, g u := by
    refine (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
      m0 / 2 = ∫ _ in (1 / 2 : ℝ)..1, m0).trans_le ?_
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _) fun u hu ↦ mul_le_mul
        (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hu.1])) 1)
        (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hu.1])) 1)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) 1)] at hint_val
  linarith

/-- Whenever $\delta > 0$, $y \mapsto \exp(s |y|)$ is Bochner integrable against
`rwMetropolisKernel δ (laplaceUnnormDensity β) x` for all $\beta, s, x \in \mathbb{R}$. -/
theorem integrable_exp_abs_rwMetropolisKernel_laplaceUnnormDensity {δ : ℝ} (hδ : 0 < δ)
    (β s x : ℝ) : Integrable (fun y : ℝ ↦ Real.exp (s * |y|))
      (rwMetropolisKernel δ (laplaceUnnormDensity β) x) :=
  integrable_rwMetropolisKernel_of_continuous hδ (measurable_laplaceUnnormDensity β)
    (by fun_prop) x

/-- Evenness $M(-x) = M(x)$ of the one-step exponential moment function of the Laplace
random-walk Metropolis kernel. -/
theorem integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_neg (β s δ x : ℝ) :
    ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) (-x)) =
      ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) := by
  by_cases hδ : 0 < δ
  · have hf : Continuous (fun y : ℝ ↦ Real.exp (s * |y|)) := by fun_prop
    rw [integral_rwMetropolisKernel_of_continuous hδ (measurable_laplaceUnnormDensity β) hf (-x),
      integral_rwMetropolisKernel_of_continuous hδ (measurable_laplaceUnnormDensity β) hf x]
    simp_rw [toReal_targetRatioAcceptProb_laplaceUnnormDensity, abs_neg]
    have hneg : ∀ h : ℝ → ℝ, (∀ y, h (-y) = h y) →
        (∫ y in (-x - δ)..(-x + δ), h y) = ∫ y in (x - δ)..(x + δ), h y := fun h heven ↦ by
      have := intervalIntegral.integral_comp_neg h (a := x - δ) (b := x + δ)
      simpa [heven, show -(x + δ) = -x - δ by ring, show -(x - δ) = -x + δ by ring] using this.symm
    rw [hneg _ (fun y ↦ by simp), hneg _ (fun y ↦ by simp)]
  · simp [rwMetropolisKernel_of_nonpos (not_lt.mp hδ)]

private noncomputable def laplaceAcceptReal (β u y : ℝ) : ℝ := min 1 (Real.exp (β * (u - |y|)))

private lemma laplaceAcceptReal_neg (β u y : ℝ) :
    laplaceAcceptReal β u (-y) = laplaceAcceptReal β u y := by simp [laplaceAcceptReal]

private lemma continuous_laplaceAcceptReal (β u : ℝ) : Continuous (laplaceAcceptReal β u) :=
  continuous_const.min (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
    continuous_abs)))

private lemma laplace_moment_eq_laplaceAcceptReal {β s δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) =
      (1 / (2 * δ)) *
          (∫ y in (|x| - δ)..(|x| + δ), laplaceAcceptReal β |x| y * Real.exp (s * |y|)) +
        (1 - (1 / (2 * δ)) * ∫ y in (|x| - δ)..(|x| + δ), laplaceAcceptReal β |x| y) *
          Real.exp (s * |x|) := by
  have heq : ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) =
      ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) |x|) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_neg]
  rw [heq, integral_rwMetropolisKernel_of_continuous hδ (measurable_laplaceUnnormDensity β)
    (by fun_prop) |x|]
  simp_rw [toReal_targetRatioAcceptProb_laplaceUnnormDensity, abs_abs]; rfl

private lemma integral_split_three {h : ℝ → ℝ} (hh : Continuous h) (a b c d : ℝ) :
    ∫ y in a..d, h y = (∫ y in a..b, h y) + (∫ y in b..c, h y) + ∫ y in c..d, h y := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable a c)
      (hh.intervalIntegrable c d),
    ← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable a b)
      (hh.intervalIntegrable b c)]

private lemma integral_laplaceAcceptReal_right (u δ : ℝ) {β s : ℝ} (hu : 0 ≤ u) (hβ : 0 < β)
    (hsβ : s < β) (hδ : 0 ≤ δ) :
    (∫ y in u..(u + δ), laplaceAcceptReal β u y) = (1 - Real.exp (-β * δ)) / β ∧
      (∫ y in u..(u + δ), laplaceAcceptReal β u y * Real.exp (s * |y|)) =
        Real.exp (s * u) * (1 - Real.exp (-(β - s) * δ)) / (β - s) := by
  have hβs : β - s ≠ 0 := (sub_pos.mpr hsβ).ne'
  have hpt : ∀ y ∈ uIcc u (u + δ), laplaceAcceptReal β u y = Real.exp (β * u + (-β) * y) := by
    intro y hy; rw [uIcc_of_le (by linarith)] at hy
    rw [laplaceAcceptReal, abs_of_nonneg (hu.trans hy.1),
      min_eq_right (Real.exp_le_one_iff.mpr (by nlinarith [hy.1]))]
    congr 1; ring
  have hpt_f : ∀ y ∈ uIcc u (u + δ),
      laplaceAcceptReal β u y * Real.exp (s * |y|) = Real.exp (β * u + (-(β - s)) * y) := by
    intro y hy; rw [hpt y hy]; rw [uIcc_of_le (by linarith)] at hy
    rw [abs_of_nonneg (hu.trans hy.1), ← Real.exp_add]; congr 1; ring
  constructor
  · rw [intervalIntegral.integral_congr hpt,
      intervalIntegral_exp_add_mul (β * u) (-β) u (u + δ) (neg_ne_zero.mpr hβ.ne'),
      show β * u + -β * (u + δ) = -β * δ by ring, show β * u + -β * u = 0 by ring, Real.exp_zero]
    field_simp; ring
  · rw [intervalIntegral.integral_congr hpt_f,
      intervalIntegral_exp_add_mul (β * u) (-(β - s)) u (u + δ) (neg_ne_zero.mpr hβs),
      show β * u + -(β - s) * (u + δ) = s * u + (-(β - s) * δ) by ring,
      show β * u + -(β - s) * u = s * u by ring, Real.exp_add]
    field_simp; ring

private lemma laplace_moment_eq_of_lower {β s δ : ℝ} (hs₀ : 0 < s) (hsβ : s < β) (hδ : 0 < δ)
    (x : ℝ) : ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) =
      (1 / (2 * δ)) *
          ((∫ y in (|x| - δ)..|x|, laplaceAcceptReal β |x| y * Real.exp (s * |y|)) +
            Real.exp (s * |x|) * (1 - Real.exp (-(β - s) * δ)) / (β - s)) +
        (1 - (1 / (2 * δ)) *
          ((∫ y in (|x| - δ)..|x|, laplaceAcceptReal β |x| y) +
            (1 - Real.exp (-β * δ)) / β)) * Real.exp (s * |x|) := by
  have hc1 := continuous_laplaceAcceptReal β |x|
  have hcf : Continuous (fun y ↦ laplaceAcceptReal β |x| y * Real.exp (s * |y|)) :=
    hc1.mul (by fun_prop)
  obtain ⟨hr1, hrf⟩ := integral_laplaceAcceptReal_right |x| δ (abs_nonneg x) (hs₀.trans hsβ)
    hsβ hδ.le
  rw [laplace_moment_eq_laplaceAcceptReal hδ x,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (|x| - δ) |x|) (hcf.intervalIntegrable |x| (|x| + δ)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (|x| - δ) |x|) (hc1.intervalIntegrable |x| (|x| + δ)),
    hrf, hr1]

private lemma integral_laplaceAcceptReal_mid_nonneg (a c u : ℝ) {β s : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hcu : c ≤ u) (hβ : 0 ≤ β) (hs : s ≠ 0) :
    (∫ y in a..c, laplaceAcceptReal β u y) = c - a ∧
      (∫ y in a..c, laplaceAcceptReal β u y * Real.exp (s * |y|)) =
        (Real.exp (s * c) - Real.exp (s * a)) / s := by
  have hpt : ∀ y ∈ uIcc a c, laplaceAcceptReal β u y = 1 := by
    intro y hy; rw [uIcc_of_le hac] at hy
    rw [laplaceAcceptReal, abs_of_nonneg (ha.trans hy.1),
      min_eq_left (Real.one_le_exp (by nlinarith [hy.2, hcu]))]
  have hpt_f : ∀ y ∈ uIcc a c,
      laplaceAcceptReal β u y * Real.exp (s * |y|) = Real.exp (s * y) := by
    intro y hy; rw [hpt y hy, one_mul]; rw [uIcc_of_le hac] at hy
    rw [abs_of_nonneg (ha.trans hy.1)]
  exact ⟨by rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const,
      smul_eq_mul, mul_one],
    by rw [intervalIntegral.integral_congr hpt_f, intervalIntegral_exp_mul s a c hs]⟩

private lemma integral_laplaceAcceptReal_mid_nonpos (b u : ℝ) {β s : ℝ} (hbu : -u ≤ b)
    (hb0 : b ≤ 0) (hβ : 0 ≤ β) (hs : s ≠ 0) : (∫ y in b..0, laplaceAcceptReal β u y) = -b ∧
      (∫ y in b..0, laplaceAcceptReal β u y * Real.exp (s * |y|)) =
        (Real.exp (-s * b) - 1) / s := by
  obtain ⟨h1, hf⟩ := integral_laplaceAcceptReal_mid_nonneg 0 (-b) u (s := s) le_rfl
    (by linarith) (by linarith) hβ hs
  have hn1 := intervalIntegral.integral_comp_neg (laplaceAcceptReal β u) (a := 0) (b := -b)
  have hnf := intervalIntegral.integral_comp_neg
    (fun y ↦ laplaceAcceptReal β u y * Real.exp (s * |y|)) (a := 0) (b := -b)
  simp only [laplaceAcceptReal_neg, abs_neg, neg_neg, neg_zero] at hn1 hnf
  exact ⟨by linarith, by rw [← hnf, hf, mul_zero, Real.exp_zero]; ring_nf⟩

private lemma integral_laplaceAcceptReal_left (u δ : ℝ) {β s : ℝ} (hu : 0 ≤ u) (huδ : u ≤ δ / 2)
    (hβ : 0 < β) (hsβ : s < β) : (∫ y in (u - δ)..(-u), laplaceAcceptReal β u y) =
        (1 - Real.exp (-β * (δ - 2 * u))) / β ∧
      (∫ y in (u - δ)..(-u), laplaceAcceptReal β u y * Real.exp (s * |y|)) =
        Real.exp (s * u) * (1 - Real.exp (-(β - s) * (δ - 2 * u))) / (β - s) := by
  obtain ⟨h1, hf⟩ := integral_laplaceAcceptReal_right u (δ - 2 * u) (s := s) hu hβ hsβ (by linarith)
  have hn1 := intervalIntegral.integral_comp_neg (laplaceAcceptReal β u)
    (a := u) (b := u + (δ - 2 * u))
  have hnf := intervalIntegral.integral_comp_neg
    (fun y ↦ laplaceAcceptReal β u y * Real.exp (s * |y|)) (a := u) (b := u + (δ - 2 * u))
  simp only [laplaceAcceptReal_neg, abs_neg, show -(u + (δ - 2 * u)) = u - δ by ring] at hn1 hnf
  exact ⟨hn1.symm.trans h1, hnf.symm.trans hf⟩

/-- Exact one-step exponential moment formula in the outer tail $|x| \ge \delta$: whenever $0 < s
< \beta$ and $\delta > 0$, $\int_{\mathbb{R}} e^{s |y|}\,P_{\beta, \delta}(x, \mathrm{d}y) =
c_{\beta, s, \delta}\,e^{s |x|}$. -/
theorem integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_of_ge {β s δ x : ℝ}
    (hs₀ : 0 < s) (hsβ : s < β) (hδ : 0 < δ) (hx : δ ≤ |x|) :
    ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) =
      laplaceDriftMultiplier β s δ * Real.exp (s * |x|) := by
  obtain ⟨hm1, hmf⟩ := integral_laplaceAcceptReal_mid_nonneg (|x| - δ) |x| |x|
    (sub_nonneg.mpr hx) (by linarith) le_rfl (hs₀.trans hsβ).le hs₀.ne'
  rw [laplace_moment_eq_of_lower hs₀ hsβ hδ x, hmf, hm1, laplaceDriftMultiplier_def,
    show Real.exp (s * (|x| - δ)) = Real.exp (s * |x|) * Real.exp (-s * δ) by
      rw [← Real.exp_add]; congr 1; ring]
  have : β ≠ 0 := (hs₀.trans hsβ).ne'; have : s ≠ 0 := hs₀.ne'
  have : β - s ≠ 0 := (sub_pos.mpr hsβ).ne'; have : δ ≠ 0 := hδ.ne'
  field_simp; ring

/-- Exact one-step exponential moment formula in the intermediate collar $\delta / 2 \le |x| \le
\delta$ for $0 < s < \beta$ and $\delta > 0$. -/
theorem integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_of_mem_Icc_half {β s δ x : ℝ}
    (hs₀ : 0 < s) (hsβ : s < β) (hδ : 0 < δ) (hx : |x| ∈ Icc (δ / 2) δ) :
    ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) =
      laplaceDriftMultiplier β s δ * Real.exp (s * |x|) +
        (Real.exp (s * (δ - |x|)) + Real.exp (-s * (δ - |x|)) - 2) / (2 * s * δ) := by
  have hβ0 : 0 ≤ β := (hs₀.trans hsβ).le
  have hc1 := continuous_laplaceAcceptReal β |x|
  have hcf : Continuous (fun y ↦ laplaceAcceptReal β |x| y * Real.exp (s * |y|)) :=
    hc1.mul (by fun_prop)
  obtain ⟨hmp1, hmpf⟩ := integral_laplaceAcceptReal_mid_nonneg 0 |x| |x| le_rfl (abs_nonneg x)
    le_rfl hβ0 hs₀.ne'
  obtain ⟨hmn1, hmnf⟩ := integral_laplaceAcceptReal_mid_nonpos (|x| - δ) |x|
    (by linarith [hx.1]) (by linarith [hx.2]) hβ0 hs₀.ne'
  rw [laplace_moment_eq_of_lower hs₀ hsβ hδ x,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (|x| - δ) 0) (hcf.intervalIntegrable 0 |x|),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (|x| - δ) 0) (hc1.intervalIntegrable 0 |x|),
    hmnf, hmpf, hmn1, hmp1, laplaceDriftMultiplier_def]
  simp only [mul_zero, Real.exp_zero, sub_zero]
  rw [show Real.exp (-s * (|x| - δ)) = Real.exp (s * (δ - |x|)) by congr 1; ring,
    show Real.exp (-s * (δ - |x|)) = Real.exp (s * |x|) * Real.exp (-s * δ) by
      rw [← Real.exp_add]; congr 1; ring]
  have : β ≠ 0 := (hs₀.trans hsβ).ne'; have : s ≠ 0 := hs₀.ne'
  have : β - s ≠ 0 := (sub_pos.mpr hsβ).ne'; have : δ ≠ 0 := hδ.ne'
  field_simp; ring

/-- Exact one-step exponential moment formula in the inner core $|x| \le \delta / 2$ for $0 < s <
\beta$ and $\delta > 0$. -/
theorem integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_of_abs_le_half {β s δ x : ℝ}
    (hs₀ : 0 < s) (hsβ : s < β) (hδ : 0 < δ) (hx : |x| ≤ δ / 2) :
    ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) =
      laplaceDriftMultiplier β s δ * Real.exp (s * |x|) +
        Real.exp (s * |x|) *
          (1 / 2 - |x| / δ - (1 - Real.exp (-β * (δ - 2 * |x|))) / (2 * β * δ) +
            (1 - Real.exp (-(β - s) * (δ - 2 * |x|))) / (2 * (β - s) * δ) -
            (1 - Real.exp (-s * δ)) / (2 * s * δ)) +
        (Real.exp (s * |x|) - 1) / (s * δ) := by
  have hu : 0 ≤ |x| := abs_nonneg x
  have hβ : 0 < β := hs₀.trans hsβ
  have hc1 := continuous_laplaceAcceptReal β |x|
  have hcf : Continuous (fun y ↦ laplaceAcceptReal β |x| y * Real.exp (s * |y|)) :=
    hc1.mul (by fun_prop)
  obtain ⟨hmp1, hmpf⟩ := integral_laplaceAcceptReal_mid_nonneg 0 |x| |x| le_rfl hu le_rfl
    hβ.le hs₀.ne'
  obtain ⟨hmn1, hmnf⟩ := integral_laplaceAcceptReal_mid_nonpos (-|x|) |x| le_rfl
    (by linarith) hβ.le hs₀.ne'
  obtain ⟨hl1, hlf⟩ := integral_laplaceAcceptReal_left |x| δ hu hx hβ hsβ
  rw [laplace_moment_eq_of_lower hs₀ hsβ hδ x,
    integral_split_three hcf (|x| - δ) (-|x|) 0 |x|,
    integral_split_three hc1 (|x| - δ) (-|x|) 0 |x|,
    hlf, hmnf, hmpf, hl1, hmn1, hmp1, laplaceDriftMultiplier_def]
  simp only [mul_zero, Real.exp_zero, sub_zero, neg_neg, mul_neg]
  have : β ≠ 0 := hβ.ne'; have : s ≠ 0 := hs₀.ne'
  have : β - s ≠ 0 := (sub_pos.mpr hsβ).ne'; have : δ ≠ 0 := hδ.ne'
  field_simp; ring

/-- Global Foster–Lyapunov exponential drift inequality for the Laplace random-walk Metropolis
kernel: whenever $0 < s < \beta$ and $\delta > 0$, for every $x \in \mathbb{R}$,
$\int_{\mathbb{R}} e^{s |y|}\,P_{\beta, \delta}(x, \mathrm{d}y) \le c_{\beta, s, \delta}\,e^{s
|x|} + e^{2 s \delta}\,\mathbf{1}_{[-\delta, \delta]}(x)$. -/
theorem integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_le {β s δ : ℝ}
    (hs₀ : 0 < s) (hsβ : s < β) (hδ : 0 < δ) (x : ℝ) :
    ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) ≤
      laplaceDriftMultiplier β s δ * Real.exp (s * |x|) +
        (Icc (-δ) δ).indicator (fun _ ↦ Real.exp (2 * s * δ)) x := by
  by_cases hx : x ∈ Icc (-δ) δ
  · rw [indicator_of_mem hx]
    have hx_abs : |x| ≤ δ := abs_le.mpr hx
    have hc_nn : 0 ≤ laplaceDriftMultiplier β s δ * Real.exp (s * |x|) :=
      mul_nonneg (laplaceDriftMultiplier_pos hs₀ hsβ hδ).le (Real.exp_pos _).le
    have hM_le : ∫ y, Real.exp (s * |y|) ∂(rwMetropolisKernel δ (laplaceUnnormDensity β) x) ≤
        Real.exp (2 * s * δ) := by
      rw [laplace_moment_eq_laplaceAcceptReal hδ x]
      have hα_cont := continuous_laplaceAcceptReal β |x|
      have hint1 : (∫ y in (|x| - δ)..(|x| + δ), laplaceAcceptReal β |x| y * Real.exp (s * |y|)) ≤
          Real.exp (2 * s * δ) * ∫ y in (|x| - δ)..(|x| + δ), laplaceAcceptReal β |x| y := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hα_cont.mul (by fun_prop)).intervalIntegrable _ _)
          ((hα_cont.const_mul _).intervalIntegrable _ _) fun y hy ↦ ?_
        have hy_abs : |y| ≤ 2 * δ := by
          rw [abs_le]; simp only [mem_Icc] at hy; constructor <;> linarith [abs_nonneg x]
        have hα_nn : 0 ≤ laplaceAcceptReal β |x| y := le_min zero_le_one (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hα_nn).trans_eq
          (mul_comm _ _)
      have hint_le_2δ : (∫ y in (|x| - δ)..(|x| + δ), laplaceAcceptReal β |x| y) ≤ 2 * δ := by
        refine (intervalIntegral.integral_mono_on (by linarith) (hα_cont.intervalIntegrable _ _)
          intervalIntegrable_const fun y _ ↦ min_le_left 1 _).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hrej_nn : 0 ≤ 1 - (1 / (2 * δ)) *
          ∫ y in (|x| - δ)..(|x| + δ), laplaceAcceptReal β |x| y := by
        have := (mul_le_mul_of_nonneg_left hint_le_2δ (by positivity : 0 ≤ 1 / (2 * δ))).trans_eq
          (one_div_mul_cancel (by positivity))
        linarith
      have hx_exp : Real.exp (s * |x|) ≤ Real.exp (2 * s * δ) := Real.exp_le_exp.mpr (by nlinarith)
      have hpart1 := mul_le_mul_of_nonneg_left hint1 (by positivity : 0 ≤ 1 / (2 * δ))
      have hpart2 := mul_le_mul_of_nonneg_left hx_exp hrej_nn
      linarith
    linarith
  · rw [indicator_of_notMem hx, add_zero]
    have hx_ge : δ ≤ |x| := by by_contra! hlt; exact hx (abs_le.mp hlt.le)
    exact (integral_exp_abs_rwMetropolisKernel_laplaceUnnormDensity_of_ge hs₀ hsβ hδ hx_ge).le

/-- Concrete two-step small-set Lebesgue minorization witness for the Laplace random-walk
Metropolis kernel at $\delta = 2$ and $\beta = 1$: for all $x \in [-2, 2]$ and measurable $A
\subseteq \mathbb{R}$, $\frac{e^{-2}}{16}\,\lambda_{\mathbb{R}}(A \cap [-1, 1]) \le
\bigl((K^{\mathrm{RW}}_{2, p^{\mathrm{Lap}}_1})^2(x, A)\bigr)_{\mathbb{R}}$. -/
theorem rwMetropolisKernel_laplace_two_sq_real_ge {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2)
    {A : Set ℝ} (hA : MeasurableSet A) : (Real.exp (-2) / 16) * volume.real (A ∩ Icc (-1) 1) ≤
      ((rwMetropolisKernel 2 (laplaceUnnormDensity 1) ^ 2) x).real A := by
  have hp_bdd : ∀ u ∈ Icc (-2 : ℝ) 2,
      ENNReal.ofReal (Real.exp (-2)) ≤ laplaceUnnormDensity 1 u ∧
        laplaceUnnormDensity 1 u ≤ 1 := fun u hu ↦ by
    have habs : |u| ≤ 2 := abs_le.mpr hu
    rw [laplaceUnnormDensity_def]
    exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)),
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u]))⟩
  have hge := rwMetropolisKernel_sq_real_ge_rwSmallSetMeasure (by norm_num : (0 : ℝ) < 2)
    (measurable_laplaceUnnormDensity 1) hp_bdd hx hA
  rw [div_one, ENNReal.toReal_ofReal (Real.exp_pos (-2)).le,
    rwSmallSetMeasure_real_apply (by norm_num : (0 : ℝ) < 2) A,
    show (-2 : ℝ) / 2 = -1 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num] at hge
  linarith

/-- Concrete non-uniformity witness on $\mathbb{R}$: for every $k \in \mathbb{N}$,
`(rwMetropolisKernel 2 (laplaceUnnormDensity 1)) ^ k` admits no global positive Doeblin
minorization. -/
theorem not_hasPosDoeblinMinorization_rwMetropolisKernel_laplace_two_pow (k : ℕ) :
    ¬ HasPosDoeblinMinorization (rwMetropolisKernel 2 (laplaceUnnormDensity 1) ^ k) :=
  not_hasPosDoeblinMinorization_rwMetropolisKernel_pow 2 (laplaceUnnormDensity 1) k

/-- Nontrivial continuum witness of a Markov kernel on $\mathbb{R}$ that fails to admit any
positive Doeblin minorization. -/
theorem exists_isMarkovKernel_not_hasPosDoeblinMinorization_real :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ ¬ HasPosDoeblinMinorization κ :=
  ⟨rwMetropolisKernel 2 (laplaceUnnormDensity 1),
    isMarkovKernel_rwMetropolisKernel (by norm_num) (measurable_laplaceUnnormDensity 1),
    by simpa using not_hasPosDoeblinMinorization_rwMetropolisKernel_laplace_two_pow 1⟩

end ProbabilityTheory
