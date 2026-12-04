module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyBPLG
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Smooth Cauchy Kernel, Melnikov Curvature Identity, and Plancherel Multiplier Bound

This module develops the smooth-cutoff Calderón–Zygmund Cauchy kernel, Melnikov's curvature
identity, and the frequency-space difference-quotient multiplier bound on Lipschitz graphs:

1. **Smooth-cutoff Cauchy kernel**: The piecewise-linear radial cutoff
   $\varphi_{\mathrm{cut}}(t) = \min(1, \max(0, t - 1))$ defines the continuous antisymmetric kernel
   $K_\varepsilon(z) = \varphi_{\mathrm{cut}}(\|z\| / \varepsilon) / z$ satisfying uniform
   Calderón–Zygmund size $\|K_\varepsilon(z)\| \le \|z\|^{-1}$ and smoothness
   $\|K_\varepsilon(z) - K_\varepsilon(w)\| \le 6 \|z - w\| / \|z\|^2$ (for $2 \|z - w\| \le \|z\|$)
   independently of $\varepsilon > 0$.
2. **Melnikov's curvature identity**: For distinct $z_1, z_2, z_3 \in \mathbb{C}$,
   $2 \, \mathrm{Re}\!\left(\frac{1}{(z_1 - z_2)\overline{(z_1 - z_3)}} + \mathrm{cyc.}\right)
   = c(z_1, z_2, z_3)^2$, where $c(z_1, z_2, z_3)^2$ is the squared Menger curvature.
3. **Difference-quotient Fourier multiplier bound**: Exact Fourier transform and uniform $L^2$
   multiplier estimate for the difference-quotient kernel $K_{u, v}$ driving the Plancherel
   curvature bound on Lipschitz graphs.

## Main declarations

- `Complex.cauchyCutoff`, `Complex.smoothCauchyKernel`, `Complex.lipschitzGraphPt`,
  `Complex.lipschitzCauchyOp`, `Complex.mengerCurvatureSq`: core definitions with `@[simp]`/`_def`
  API and uniform Calderón–Zygmund kernel estimates.
- `Complex.melnikov_curvature_identity`: Melnikov's exact algebraic curvature identity.
- `Complex.diffQuotKernel`, `Complex.diffQuotMultiplier`, `Complex.fourier_diffQuotKernel_eq`,
  `Complex.lintegral_diffQuotMultiplier_sq_le`: Fourier multiplier calculus for the curvature
  integral.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology FourierTransform

namespace Complex

/-! ### 1. Smooth radial cutoff and standard Calderón–Zygmund Cauchy kernel -/

/-- Piecewise-linear smooth radial cutoff $\varphi_{\mathrm{cut}}(t) = \min(1, \max(0, t - 1))$,
vanishing for $t \le 1$ and identically $1$ for $t \ge 2$. -/
noncomputable def cauchyCutoff (t : ℝ) : ℝ :=
  min 1 (max 0 (t - 1))

/-- Definitional formula for `Complex.cauchyCutoff`. -/
theorem cauchyCutoff_def (t : ℝ) : cauchyCutoff t = min 1 (max 0 (t - 1)) := rfl

@[simp]
theorem cauchyCutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : cauchyCutoff t = 0 := by
  rw [cauchyCutoff_def, max_eq_left (by linarith), min_eq_right zero_le_one]

@[simp]
theorem cauchyCutoff_of_two_le {t : ℝ} (ht : 2 ≤ t) : cauchyCutoff t = 1 := by
  rw [cauchyCutoff_def, max_eq_right (by linarith), min_eq_left (by linarith)]

theorem cauchyCutoff_nonneg (t : ℝ) : 0 ≤ cauchyCutoff t :=
  le_min zero_le_one (le_max_left _ _)

theorem cauchyCutoff_le_one (t : ℝ) : cauchyCutoff t ≤ 1 :=
  min_le_left _ _

theorem lipschitzWith_cauchyCutoff : LipschitzWith 1 cauchyCutoff := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  simp only [cauchyCutoff_def, NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_le]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonpos (sub_nonpos.mpr h12)]
    constructor
    · simp only [min_def, max_def]; split_ifs <;> linarith
    · simp only [min_def, max_def]; split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    constructor
    · simp only [min_def, max_def]; split_ifs <;> linarith
    · simp only [min_def, max_def]; split_ifs <;> linarith

/-- Smooth-cutoff Cauchy kernel $K_\varepsilon(z) = \varphi_{\mathrm{cut}}(\|z\| / \varepsilon) / z$
at scale $\varepsilon \in \mathbb{R}$. -/
noncomputable def smoothCauchyKernel (ε : ℝ) (z : ℂ) : ℂ :=
  (cauchyCutoff (‖z‖ / ε) : ℂ) / z

/-- Definitional formula for `Complex.smoothCauchyKernel`. -/
theorem smoothCauchyKernel_def (ε : ℝ) (z : ℂ) :
    smoothCauchyKernel ε z = (cauchyCutoff (‖z‖ / ε) : ℂ) / z := rfl

@[simp]
theorem smoothCauchyKernel_neg (ε : ℝ) (z : ℂ) :
    smoothCauchyKernel ε (-z) = -smoothCauchyKernel ε z := by
  simp [smoothCauchyKernel_def, div_neg]

@[simp]
theorem smoothCauchyKernel_zero (ε : ℝ) : smoothCauchyKernel ε 0 = 0 := by
  simp [smoothCauchyKernel_def]

theorem smoothCauchyKernel_of_norm_le {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ ≤ ε) :
    smoothCauchyKernel ε z = 0 := by
  rw [smoothCauchyKernel_def, cauchyCutoff_of_le_one ((div_le_one hε).mpr hz),
    Complex.ofReal_zero, zero_div]

theorem smoothCauchyKernel_of_two_mul_le {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 2 * ε ≤ ‖z‖) :
    smoothCauchyKernel ε z = z⁻¹ := by
  have hge : 2 ≤ ‖z‖ / ε := (le_div_iff₀ hε).mpr hz
  rw [smoothCauchyKernel_def, cauchyCutoff_of_two_le hge, Complex.ofReal_one, one_div]

theorem continuous_smoothCauchyKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothCauchyKernel ε) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hev : smoothCauchyKernel ε =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact smoothCauchyKernel_of_norm_le hε hw.le
    exact (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) 0).congr hev.symm
  · have hnum : ContinuousAt (fun w : ℂ ↦ (cauchyCutoff (‖w‖ / ε) : ℂ)) z :=
      (Complex.continuous_ofReal.comp
        (lipschitzWith_cauchyCutoff.continuous.comp
          (continuous_norm.div_const ε))).continuousAt
    exact hnum.div continuousAt_id hz

theorem norm_smoothCauchyKernel_le_inv (ε : ℝ) (z : ℂ) :
    ‖smoothCauchyKernel ε z‖ ≤ ‖z‖⁻¹ := by
  rw [smoothCauchyKernel_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (cauchyCutoff_nonneg _), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg z)) (cauchyCutoff_le_one _)

theorem norm_smoothCauchyKernel_le_inv_eps {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖smoothCauchyKernel ε z‖ ≤ ε⁻¹ := by
  by_cases hz : ‖z‖ ≤ ε
  · rw [smoothCauchyKernel_of_norm_le hε hz, norm_zero]
    positivity
  · have hlt : ε < ‖z‖ := lt_of_not_ge hz
    exact (norm_smoothCauchyKernel_le_inv ε z).trans
      ((inv_le_inv₀ (hε.trans hlt) hε).mpr hlt.le)

/-- Uniform standard Calderón–Zygmund smoothness estimate for `Complex.smoothCauchyKernel`:
for all $\varepsilon > 0$ and all $z, w \in \mathbb{C}$ with $2 \|z - w\| \le \|z\|$,
$\|K_\varepsilon(z) - K_\varepsilon(w)\| \le 6 \|z - w\| / \|z\|^2$. -/
theorem norm_smoothCauchyKernel_sub_le {ε : ℝ} (hε : 0 < ε) {z w : ℂ}
    (hzw : 2 * ‖z - w‖ ≤ ‖z‖) :
    ‖smoothCauchyKernel ε z - smoothCauchyKernel ε w‖ ≤ 6 * ‖z - w‖ / ‖z‖ ^ 2 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [norm_zero, zero_sub, norm_neg] at hzw
    have hw0 : w = 0 := norm_eq_zero.mp (by linarith [norm_nonneg w])
    subst hw0
    simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hw_ge : ‖z‖ / 2 ≤ ‖w‖ := by
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (z - w) w
    linarith
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_ge
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hsplit : smoothCauchyKernel ε z - smoothCauchyKernel ε w =
      ((cauchyCutoff (‖z‖ / ε) - cauchyCutoff (‖w‖ / ε) : ℝ) : ℂ) / z +
      (cauchyCutoff (‖w‖ / ε) : ℂ) * (w - z) / (z * w) := by
    simp only [smoothCauchyKernel_def]
    push_cast
    field_simp [hz0, hw0]
    ring
  have hterm2 : ‖(cauchyCutoff (‖w‖ / ε) : ℂ) * (w - z) / (z * w)‖ ≤
      2 * ‖z - w‖ / ‖z‖ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (cauchyCutoff_nonneg _), norm_sub_rev]
    have h1 : cauchyCutoff (‖w‖ / ε) * ‖z - w‖ ≤ ‖z - w‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (cauchyCutoff_le_one _)
    have h2 : ‖z‖ ^ 2 / 2 ≤ ‖z‖ * ‖w‖ := by nlinarith
    calc cauchyCutoff (‖w‖ / ε) * ‖z - w‖ / (‖z‖ * ‖w‖)
        ≤ ‖z - w‖ / (‖z‖ * ‖w‖) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ ‖z - w‖ / (‖z‖ ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h2
      _ = 2 * ‖z - w‖ / ‖z‖ ^ 2 := by ring
  have hterm1 : ‖((cauchyCutoff (‖z‖ / ε) - cauchyCutoff (‖w‖ / ε) : ℝ) : ℂ) / z‖ ≤
      4 * ‖z - w‖ / ‖z‖ ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    by_cases hbig : 4 * ε ≤ ‖z‖
    · have hz2 : 2 ≤ ‖z‖ / ε := (le_div_iff₀ hε).mpr (by linarith)
      have hw2 : 2 ≤ ‖w‖ / ε := (le_div_iff₀ hε).mpr (by linarith)
      rw [cauchyCutoff_of_two_le hz2, cauchyCutoff_of_two_le hw2, sub_self, abs_zero, zero_div]
      positivity
    · have hz_lt : ‖z‖ < 4 * ε := lt_of_not_ge hbig
      have hlip := lipschitzWith_cauchyCutoff.dist_le_mul (‖z‖ / ε) (‖w‖ / ε)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      have hsub_div : |‖z‖ / ε - ‖w‖ / ε| ≤ ‖z - w‖ / ε := by
        rw [← sub_div, abs_div, abs_of_pos hε]
        exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le z w) hε.le
      have hinv : ε⁻¹ ≤ 4 / ‖z‖ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hε hz_pos]
        linarith
      calc |cauchyCutoff (‖z‖ / ε) - cauchyCutoff (‖w‖ / ε)| / ‖z‖
          ≤ (‖z - w‖ / ε) / ‖z‖ := div_le_div_of_nonneg_right (hlip.trans hsub_div) hz_pos.le
        _ = ‖z - w‖ * ε⁻¹ / ‖z‖ := by ring
        _ ≤ ‖z - w‖ * (4 / ‖z‖) / ‖z‖ := by
            gcongr
        _ = 4 * ‖z - w‖ / ‖z‖ ^ 2 := by ring
  calc ‖smoothCauchyKernel ε z - smoothCauchyKernel ε w‖
      ≤ ‖((cauchyCutoff (‖z‖ / ε) - cauchyCutoff (‖w‖ / ε) : ℝ) : ℂ) / z‖ +
        ‖(cauchyCutoff (‖w‖ / ε) : ℂ) * (w - z) / (z * w)‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ ≤ 4 * ‖z - w‖ / ‖z‖ ^ 2 + 2 * ‖z - w‖ / ‖z‖ ^ 2 := add_le_add hterm1 hterm2
    _ = 6 * ‖z - w‖ / ‖z‖ ^ 2 := by ring

/-! ### 2. Lipschitz graph parameterization and smooth Cauchy operator on $\mathbb{R}$ -/

/-- Canonical point $t + i \varphi(t) \in \mathbb{C}$ on the graph of
$\varphi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def lipschitzGraphPt (φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) + Complex.I * (φ t : ℂ)

/-- Definitional formula for `Complex.lipschitzGraphPt`. -/
theorem lipschitzGraphPt_def (φ : ℝ → ℝ) (t : ℝ) :
    lipschitzGraphPt φ t = (t : ℂ) + Complex.I * (φ t : ℂ) := rfl

@[simp]
theorem lipschitzGraphPt_re (φ : ℝ → ℝ) (t : ℝ) : (lipschitzGraphPt φ t).re = t := by
  simp [lipschitzGraphPt_def]

@[simp]
theorem lipschitzGraphPt_im (φ : ℝ → ℝ) (t : ℝ) : (lipschitzGraphPt φ t).im = φ t := by
  simp [lipschitzGraphPt_def]

theorem abs_sub_le_norm_lipschitzGraphPt_sub (φ : ℝ → ℝ) (s t : ℝ) :
    |s - t| ≤ ‖lipschitzGraphPt φ s - lipschitzGraphPt φ t‖ := by
  simpa [Complex.sub_re] using Complex.abs_re_le_norm (lipschitzGraphPt φ s - lipschitzGraphPt φ t)

theorem norm_lipschitzGraphPt_sub_le {L : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L φ) (s t : ℝ) :
    ‖lipschitzGraphPt φ s - lipschitzGraphPt φ t‖ ≤ (1 + (L : ℝ)) * |s - t| := by
  have hdiff : lipschitzGraphPt φ s - lipschitzGraphPt φ t =
      ((s - t : ℝ) : ℂ) + Complex.I * ((φ s - φ t : ℝ) : ℂ) := by
    simp only [lipschitzGraphPt_def]; push_cast; ring
  rw [hdiff]
  have hφ_bd : |φ s - φ t| ≤ (L : ℝ) * |s - t| := by
    simpa [Real.dist_eq] using hφ.dist_le_mul s t
  calc ‖((s - t : ℝ) : ℂ) + Complex.I * ((φ s - φ t : ℝ) : ℂ)‖
      ≤ ‖((s - t : ℝ) : ℂ)‖ + ‖Complex.I * ((φ s - φ t : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |s - t| + |φ s - φ t| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |s - t| + (L : ℝ) * |s - t| := by linarith
    _ = (1 + (L : ℝ)) * |s - t| := by ring

/-- Smooth-cutoff Cauchy operator on a Lipschitz graph $\gamma_\varphi(t) = t + i \varphi(t)$,
acting on functions on $\mathbb{R}$ with respect to Lebesgue measure. -/
noncomputable def lipschitzCauchyOp (φ : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y

/-- Definitional formula for `Complex.lipschitzCauchyOp`. -/
theorem lipschitzCauchyOp_def (φ : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lipschitzCauchyOp φ ε f x =
      ∫ y : ℝ, smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y := rfl

/-! ### 3. Melnikov's algebraic curvature identity -/

/-- Squared Menger curvature $c(z_1, z_2, z_3)^2$ of three points $z_1, z_2, z_3 \in \mathbb{C}$,
equal to $4\,\mathrm{Im}(\overline{z_2 - z_1}(z_3 - z_1))^2 /
(\|z_1 - z_2\|^2 \|z_2 - z_3\|^2 \|z_3 - z_1\|^2)$. -/
noncomputable def mengerCurvatureSq (z₁ z₂ z₃ : ℂ) : ℝ :=
  4 * (star (z₂ - z₁) * (z₃ - z₁)).im ^ 2 /
    (‖z₁ - z₂‖ ^ 2 * ‖z₂ - z₃‖ ^ 2 * ‖z₃ - z₁‖ ^ 2)

theorem mengerCurvatureSq_def (z₁ z₂ z₃ : ℂ) :
    mengerCurvatureSq z₁ z₂ z₃ =
      4 * (star (z₂ - z₁) * (z₃ - z₁)).im ^ 2 /
        (‖z₁ - z₂‖ ^ 2 * ‖z₂ - z₃‖ ^ 2 * ‖z₃ - z₁‖ ^ 2) := rfl

theorem mengerCurvatureSq_nonneg (z₁ z₂ z₃ : ℂ) : 0 ≤ mengerCurvatureSq z₁ z₂ z₃ := by
  rw [mengerCurvatureSq_def]
  positivity

/-- **Melnikov's algebraic curvature identity** (1995): for pairwise distinct
$z_1, z_2, z_3 \in \mathbb{C}$,
$2 \, \mathrm{Re}\!\left(\frac{1}{(z_1 - z_2)\overline{(z_1 - z_3)}} +
\frac{1}{(z_2 - z_3)\overline{(z_2 - z_1)}} +
\frac{1}{(z_3 - z_1)\overline{(z_3 - z_2)}}\right) = c(z_1, z_2, z_3)^2$. -/
theorem melnikov_curvature_identity {z₁ z₂ z₃ : ℂ} (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃)
    (h31 : z₃ ≠ z₁) :
    2 * (((z₁ - z₂) * star (z₁ - z₃))⁻¹ + ((z₂ - z₃) * star (z₂ - z₁))⁻¹ +
      ((z₃ - z₁) * star (z₃ - z₂))⁻¹).re = mengerCurvatureSq z₁ z₂ z₃ := by
  set a : ℂ := z₂ - z₁
  set b : ℂ := z₃ - z₁
  have ha0 : a ≠ 0 := sub_ne_zero.mpr h12.symm
  have hb0 : b ≠ 0 := sub_ne_zero.mpr h31
  have hab0 : b - a ≠ 0 := by
    have : b - a = z₃ - z₂ := by dsimp [a, b]; ring
    rw [this]; exact sub_ne_zero.mpr h23.symm
  have h1 : ((z₁ - z₂) * star (z₁ - z₃))⁻¹ = (star a * b) / (‖a‖ ^ 2 * ‖b‖ ^ 2 : ℂ) := by
    have heq1 : z₁ - z₂ = -a := by dsimp [a]; ring
    have heq2 : z₁ - z₃ = -b := by dsimp [b]; ring
    rw [heq1, heq2, star_neg, neg_mul_neg]
    have hna : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have hnb : (‖b‖ : ℂ) ^ 2 = b * star b := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have ha_star : star a ≠ 0 := star_ne_zero.mpr ha0
    have hb_star : star b ≠ 0 := star_ne_zero.mpr hb0
    rw [hna, hnb]
    field_simp [ha0, hb0, ha_star, hb_star]
  have h2 : ((z₂ - z₃) * star (z₂ - z₁))⁻¹ =
      (-(star (b - a) * a)) / (‖b - a‖ ^ 2 * ‖a‖ ^ 2 : ℂ) := by
    have heq1 : z₂ - z₃ = -(b - a) := by dsimp [a, b]; ring
    have heq2 : z₂ - z₁ = a := rfl
    rw [heq1, heq2]
    have hna : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have hnba : (‖b - a‖ : ℂ) ^ 2 = (b - a) * star (b - a) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have ha_star : star a ≠ 0 := star_ne_zero.mpr ha0
    have hab_star : star (b - a) ≠ 0 := star_ne_zero.mpr hab0
    rw [hna, hnba]
    field_simp [ha0, hab0, ha_star, hab_star]
  have h3 : ((z₃ - z₁) * star (z₃ - z₂))⁻¹ =
      (star b * (b - a)) / (‖b‖ ^ 2 * ‖b - a‖ ^ 2 : ℂ) := by
    have heq1 : z₃ - z₁ = b := rfl
    have heq2 : z₃ - z₂ = b - a := by dsimp [a, b]; ring
    rw [heq1, heq2]
    have hnb : (‖b‖ : ℂ) ^ 2 = b * star b := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have hnba : (‖b - a‖ : ℂ) ^ 2 = (b - a) * star (b - a) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    have hb_star : star b ≠ 0 := star_ne_zero.mpr hb0
    have hab_star : star (b - a) ≠ 0 := star_ne_zero.mpr hab0
    rw [hnb, hnba]
    field_simp [hb0, hab0, hb_star, hab_star]
  rw [h1, h2, h3]
  have hre_div : ∀ (w : ℂ) (r : ℝ), (w / (r : ℂ)).re = w.re / r := fun w r ↦ by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, ← div_eq_mul_inv]
  have hden_a : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
  have hden_b : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb0)
  have hden_ab : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hab0)
  have hre_sum : ((star a * b) / (‖a‖ ^ 2 * ‖b‖ ^ 2 : ℂ) +
      (-(star (b - a) * a)) / (‖b - a‖ ^ 2 * ‖a‖ ^ 2 : ℂ) +
      (star b * (b - a)) / (‖b‖ ^ 2 * ‖b - a‖ ^ 2 : ℂ)).re =
      (star a * b).re / (‖a‖ ^ 2 * ‖b‖ ^ 2) +
      (-(star (b - a) * a)).re / (‖b - a‖ ^ 2 * ‖a‖ ^ 2) +
      (star b * (b - a)).re / (‖b‖ ^ 2 * ‖b - a‖ ^ 2) := by
    rw [Complex.add_re, Complex.add_re]
    norm_cast
    rw [hre_div, hre_div, hre_div]
  rw [hre_sum, mengerCurvatureSq_def]
  have hnorm_eq : ‖z₁ - z₂‖ ^ 2 * ‖z₂ - z₃‖ ^ 2 * ‖z₃ - z₁‖ ^ 2 =
      ‖a‖ ^ 2 * ‖b - a‖ ^ 2 * ‖b‖ ^ 2 := by
    have e1 : ‖z₁ - z₂‖ = ‖a‖ := by rw [norm_sub_rev]
    have e2 : ‖z₂ - z₃‖ = ‖b - a‖ := by
      have : z₂ - z₃ = -(b - a) := by dsimp [a, b]; ring
      rw [this, norm_neg]
    have e3 : ‖z₃ - z₁‖ = ‖b‖ := rfl
    rw [e1, e2, e3]
  rw [hnorm_eq]
  have hna : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnab : ‖b - a‖ ^ 2 = (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hre1 : (star a * b).re = a.re * b.re + a.im * b.im := by
    simp [Complex.mul_re]
  have hre2 : (-(star (b - a) * a)).re = -((b.re - a.re) * a.re + (b.im - a.im) * a.im) := by
    simp [Complex.mul_re]
    ring
  have hre3 : (star b * (b - a)).re = b.re * (b.re - a.re) + b.im * (b.im - a.im) := by
    simp [Complex.mul_re]
  have him : (star a * b).im = a.re * b.im - a.im * b.re := by
    simp [Complex.mul_im]
    ring
  rw [hre1, hre2, hre3, him]
  field_simp [hden_a.ne', hden_b.ne', hden_ab.ne']
  rw [hna, hnb, hnab]
  ring

theorem mengerCurvatureSq_symm₁₂ (z₁ z₂ z₃ : ℂ) :
    mengerCurvatureSq z₁ z₂ z₃ = mengerCurvatureSq z₂ z₁ z₃ := by
  simp only [mengerCurvatureSq_def]
  have h1 : ‖z₁ - z₂‖ = ‖z₂ - z₁‖ := norm_sub_rev _ _
  have h2 : ‖z₂ - z₃‖ * ‖z₃ - z₁‖ = ‖z₁ - z₃‖ * ‖z₃ - z₂‖ := by
    rw [norm_sub_rev z₂ z₃, norm_sub_rev z₃ z₁, mul_comm]
  have him : (star (z₂ - z₁) * (z₃ - z₁)).im ^ 2 = (star (z₁ - z₂) * (z₃ - z₂)).im ^ 2 := by
    have hcalc : (star (z₂ - z₁) * (z₃ - z₁)).im = -(star (z₁ - z₂) * (z₃ - z₂)).im := by
      simp [Complex.mul_im]
      ring
    rw [hcalc, neg_sq]
  rw [him, h1, norm_sub_rev z₂ z₃, norm_sub_rev z₃ z₁]
  ring

theorem mengerCurvatureSq_symm₂₃ (z₁ z₂ z₃ : ℂ) :
    mengerCurvatureSq z₁ z₂ z₃ = mengerCurvatureSq z₁ z₃ z₂ := by
  simp only [mengerCurvatureSq_def]
  have him : (star (z₂ - z₁) * (z₃ - z₁)).im ^ 2 = (star (z₃ - z₁) * (z₂ - z₁)).im ^ 2 := by
    have hcalc : (star (z₂ - z₁) * (z₃ - z₁)).im = -(star (z₃ - z₁) * (z₂ - z₁)).im := by
      simp [Complex.mul_im]
      ring
    rw [hcalc, neg_sq]
  rw [him, norm_sub_rev z₂ z₃, norm_sub_rev z₃ z₁, norm_sub_rev z₁ z₂]
  ring

theorem mengerCurvatureSq_of_eq₁₂ (z₁ z₃ : ℂ) : mengerCurvatureSq z₁ z₁ z₃ = 0 := by
  simp [mengerCurvatureSq_def]

theorem mengerCurvatureSq_of_eq₂₃ (z₁ z₂ : ℂ) : mengerCurvatureSq z₁ z₂ z₂ = 0 := by
  rw [mengerCurvatureSq_symm₁₂, mengerCurvatureSq_symm₂₃, mengerCurvatureSq_of_eq₁₂]

theorem mengerCurvatureSq_of_eq₃₁ (z₁ z₂ : ℂ) : mengerCurvatureSq z₁ z₂ z₁ = 0 := by
  rw [mengerCurvatureSq_symm₂₃, mengerCurvatureSq_of_eq₁₂]

/-! ### 4. Curvature $L^2$ bound on an $L_0$-Lipschitz graph via Plancherel -/

/-- Exact integral of $t^{-2}$ over $(c, \infty)$ for $c > 0$. -/
theorem lintegral_inv_sq_Ioi {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Set.Ioi c, ENNReal.ofReal (x ^ 2)⁻¹ = ENNReal.ofReal c⁻¹ := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  have heq : Set.EqOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi c) := by
    intro x hx
    have hx_pos : 0 < x := hc.trans hx
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ congrArg ENNReal.ofReal (heq hx)),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact Real.rpow_nonneg (hc.trans hx).le _),
    integral_Ioi_rpow_of_lt (by norm_num) hc]
  congr 1
  have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]
  ring

private lemma lintegral_inv_cube_Ioi {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Set.Ioi c, ENNReal.ofReal (x ^ 3)⁻¹ = ENNReal.ofReal (2 * c ^ 2)⁻¹ := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-3 : ℝ)) (Set.Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  have heq : Set.EqOn (fun x : ℝ ↦ (x ^ 3)⁻¹) (fun x : ℝ ↦ x ^ (-3 : ℝ)) (Set.Ioi c) := by
    intro x hx
    have hx_pos : 0 < x := hc.trans hx
    dsimp only
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ congrArg ENNReal.ofReal (heq hx)),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact Real.rpow_nonneg (hc.trans hx).le _),
    integral_Ioi_rpow_of_lt (by norm_num) hc]
  congr 1
  rw [show (-3 : ℝ) + 1 = -2 by norm_num,
    show c ^ (-2 : ℝ) = (c ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast]]
  field_simp

private lemma lintegral_inv_add_sq_Ioi {a b : ℝ} (hab : 0 < a + b) :
    ∫⁻ u in Set.Ioi a, ENNReal.ofReal ((u + b) ^ 2)⁻¹ = ENNReal.ofReal (a + b)⁻¹ := by
  have hshift : ∫⁻ u in Set.Ioi a, ENNReal.ofReal ((u + b) ^ 2)⁻¹ =
      ∫⁻ x in Set.Ioi (a + b), ENNReal.ofReal (x ^ 2)⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have hcomp : (fun u : ℝ ↦ Set.indicator (Set.Ioi a)
        (fun t ↦ ENNReal.ofReal ((t + b) ^ 2)⁻¹) u) =
        fun u ↦ Set.indicator (Set.Ioi (a + b)) (fun x ↦ ENNReal.ofReal (x ^ 2)⁻¹) (u + b) := by
      ext u
      by_cases hu : a < u
      · have h1 : a + b < u + b := by linarith
        simp [Set.mem_Ioi, hu, h1]
      · have h1 : ¬ a + b < u + b := by linarith
        simp [Set.mem_Ioi, hu, h1]
    rw [hcomp, lintegral_add_right_eq_self _ b]
  rw [hshift, lintegral_inv_sq_Ioi hab]

/-- Difference-quotient kernel $K_{u, v}(s) = v^{-1} \mathbf{1}_{(-v, 0]}(s) -
u^{-1} \mathbf{1}_{(0, u]}(s)$ for $u, v > 0$. -/
noncomputable def diffQuotKernel (u v s : ℝ) : ℂ :=
  ((v⁻¹ : ℝ) : ℂ) * Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ (1 : ℂ)) s -
    ((u⁻¹ : ℝ) : ℂ) * Set.indicator (Set.Ioc 0 u) (fun _ ↦ (1 : ℂ)) s

/-- Definitional formula for `Complex.diffQuotKernel`. -/
theorem diffQuotKernel_def (u v s : ℝ) :
    diffQuotKernel u v s =
      ((v⁻¹ : ℝ) : ℂ) * Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ (1 : ℂ)) s -
        ((u⁻¹ : ℝ) : ℂ) * Set.indicator (Set.Ioc 0 u) (fun _ ↦ (1 : ℂ)) s := rfl

/-- Explicit Fourier transform of `Complex.diffQuotKernel u v` at frequency `ξ`. -/
noncomputable def diffQuotMultiplier (u v ξ : ℝ) : ℂ :=
  if ξ = 0 then 0
  else
    let α : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    ((v : ℂ) * α)⁻¹ * (1 - Complex.exp (α * (-v : ℂ))) -
      ((u : ℂ) * α)⁻¹ * (Complex.exp (α * (u : ℂ)) - 1)

/-- Definitional formula for `Complex.diffQuotMultiplier`. -/
theorem diffQuotMultiplier_def (u v ξ : ℝ) :
    diffQuotMultiplier u v ξ =
      if ξ = 0 then 0
      else
        let α : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
        ((v : ℂ) * α)⁻¹ * (1 - Complex.exp (α * (-v : ℂ))) -
          ((u : ℂ) * α)⁻¹ * (Complex.exp (α * (u : ℂ)) - 1) := rfl

private lemma continuous_exp_fourierPhase (ξ : ℝ) :
    Continuous (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)

private lemma intervalIntegral_exp_fourierPhase {ξ : ℝ} (hξ : ξ ≠ 0) (c d : ℝ) :
    let α : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    ∫ s in c..d, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) =
      α⁻¹ * (Complex.exp (α * (d : ℂ)) - Complex.exp (α * (c : ℂ))) := by
  intro α
  have hα_ne : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ)) Complex.I_ne_zero
  have hfn : (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)) =
      fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) := by
    ext s; congr 1; dsimp [α]; push_cast; ring
  rw [hfn]
  have hderiv : ∀ s ∈ Set.uIcc c d,
      HasDerivAt (fun t : ℝ ↦ α⁻¹ * Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α s := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).const_mul α
    convert h1.cexp.const_mul α⁻¹ using 1
    field_simp [hα_ne]
  have hcont : Continuous (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable c d)]
  ring

/-- Fourier transform of the difference-quotient kernel $K_{u, v}$. -/
theorem fourier_diffQuotKernel_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (ξ : ℝ) :
    𝓕 (diffQuotKernel u v) ξ = diffQuotMultiplier u v ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint_ind : ∀ c d : ℝ,
      Integrable (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
        Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s) := by
    intro c d
    have heq : (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
        Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s) =
        Set.indicator (Set.Ioc c d)
          (fun s ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)) := by
      ext s; by_cases hs : s ∈ Set.Ioc c d <;> simp [hs]
    rw [heq]
    exact ((continuous_exp_fourierPhase ξ).integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hsplit : (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) •
      diffQuotKernel u v s) =
      fun s ↦ ((v⁻¹ : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
          Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ (1 : ℂ)) s) -
        ((u⁻¹ : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
          Set.indicator (Set.Ioc 0 u) (fun _ ↦ (1 : ℂ)) s) := by
    ext s; simp only [smul_eq_mul, diffQuotKernel_def]; ring
  rw [hsplit, integral_sub ((hint_ind (-v) 0).const_mul _) ((hint_ind 0 u).const_mul _),
    integral_const_mul, integral_const_mul]
  have hseg : ∀ c d : ℝ, c ≤ d →
      ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
        Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s =
      ∫ s in c..d, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) := by
    intro c d hcd
    have heq : (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
        Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s) =
        Set.indicator (Set.Ioc c d)
          (fun s ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)) := by
      ext s; by_cases hs : s ∈ Set.Ioc c d <;> simp [hs]
    rw [heq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hcd]
  rw [hseg (-v) 0 (by linarith), hseg 0 u hu.le]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [diffQuotMultiplier_def, ↓reduceIte, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, intervalIntegral.integral_const, mul_one, sub_zero, zero_sub,
      neg_neg, Complex.real_smul, Complex.ofReal_inv]
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp [hvC, huC]
    ring
  · simp only [diffQuotMultiplier_def, ite_eq_right hξ]
    set α : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hα_ne : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ)) Complex.I_ne_zero
    rw [intervalIntegral_exp_fourierPhase hξ (-v) 0, intervalIntegral_exp_fourierPhase hξ 0 u]
    change ((v⁻¹ : ℝ) : ℂ) *
        (α⁻¹ * (Complex.exp (α * (0 : ℂ)) - Complex.exp (α * ((-v : ℝ) : ℂ)))) -
      ((u⁻¹ : ℝ) : ℂ) *
        (α⁻¹ * (Complex.exp (α * (u : ℂ)) - Complex.exp (α * (0 : ℂ)))) =
      ((v : ℂ) * α)⁻¹ * (1 - Complex.exp (α * (-v : ℂ))) -
        ((u : ℂ) * α)⁻¹ * (Complex.exp (α * (u : ℂ)) - 1)
    simp only [mul_zero, Complex.exp_zero, Complex.ofReal_inv, Complex.ofReal_neg]
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    field_simp [hvC, huC, hα_ne]

private lemma diffQuotMultiplier_small_bound {ξ u v : ℝ} (hξ : ξ ≠ 0) (hu : 0 < u) (hv : 0 < v) :
    ‖diffQuotMultiplier u v ξ‖ ≤ 2 * Real.pi * |ξ| * (u + v) := by
  set ω : ℝ := 2 * Real.pi * |ξ|
  have hω_pos : 0 < ω := by
    have : 0 < |ξ| := abs_pos.mpr hξ
    have : 0 < Real.pi := Real.pi_pos
    positivity
  rw [← fourier_diffQuotKernel_eq hu hv ξ, Real.fourier_real_eq_integral_exp_smul]
  have hmean : ∀ c d : ℝ, c < d →
      ((d - c : ℝ) : ℂ)⁻¹ *
        (∫ s in c..d, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)) =
      ((d - c : ℝ) : ℂ)⁻¹ *
        (∫ s in c..d, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)) - 1 := by
    intro c d hcd
    rw [intervalIntegral.integral_sub ((continuous_exp_fourierPhase ξ).intervalIntegrable c d)
      intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul, mul_one,
      mul_sub]
    have hne : ((d - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hcd.ne')
    rw [inv_mul_cancel₀ hne]
  have hexp_lip : ∀ s : ℝ,
      ‖Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1‖ ≤ ω * |s| := by
    intro s
    have h1 : Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1 =
        Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) -
          Complex.exp (↑(0 : ℝ) * Complex.I) := by simp
    rw [h1]
    have hmv : ‖Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) -
        Complex.exp (↑(0 : ℝ) * Complex.I)‖ ≤ |-2 * Real.pi * s * ξ - 0| := by
      let f : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
      have hderiv : ∀ θ : ℝ, HasDerivAt f (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
        intro θ
        have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := θ)).mul_const Complex.I
        simpa [f] using h0.cexp
      have hbd : ∀ θ ∈ Set.univ, ‖deriv f θ‖ ≤ 1 := fun θ _ ↦ by
        rw [(hderiv θ).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
      simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun θ _ ↦ (hderiv θ).differentiableAt) hbd convex_univ (Set.mem_univ 0)
        (Set.mem_univ (-2 * Real.pi * s * ξ))
    refine hmv.trans_eq ?_
    rw [sub_zero]
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, ω]
    ring
  have hsplit :
      (∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) • diffQuotKernel u v s) =
      ((v : ℂ)⁻¹ * ∫ s in (-v)..0, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)) -
      ((u : ℂ)⁻¹ * ∫ s in (0 : ℝ)..u,
        (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)) := by
    have hint_ind : ∀ c d : ℝ,
        Integrable (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
          Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s) := by
      intro c d
      have heq : (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
          Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s) =
          Set.indicator (Set.Ioc c d)
            (fun s ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)) := by
        ext s; by_cases hs : s ∈ Set.Ioc c d <;> simp [hs]
      rw [heq]
      exact ((continuous_exp_fourierPhase ξ).integrableOn_Ioc).integrable_indicator
        measurableSet_Ioc
    have hfn :
        (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) • diffQuotKernel u v s) =
        fun s ↦ ((v⁻¹ : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
            Set.indicator (Set.Ioc (-v) 0) (fun _ ↦ (1 : ℂ)) s) -
          ((u⁻¹ : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
            Set.indicator (Set.Ioc 0 u) (fun _ ↦ (1 : ℂ)) s) := by
      ext s; simp only [smul_eq_mul, diffQuotKernel_def]; ring
    rw [hfn, integral_sub ((hint_ind (-v) 0).const_mul _) ((hint_ind 0 u).const_mul _),
      integral_const_mul, integral_const_mul]
    have hseg : ∀ c d : ℝ, c ≤ d →
        ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
          Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s =
        ∫ s in c..d, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) := by
      intro c d hcd
      have heq : (fun s : ℝ ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
          Set.indicator (Set.Ioc c d) (fun _ ↦ (1 : ℂ)) s) =
          Set.indicator (Set.Ioc c d)
            (fun s ↦ Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)) := by
        ext s; by_cases hs : s ∈ Set.Ioc c d <;> simp [hs]
      rw [heq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hcd]
    rw [hseg (-v) 0 (by linarith), hseg 0 u hu.le]
    have hm1 := hmean (-v) 0 (by linarith)
    have hm2 := hmean 0 u hu
    simp only [zero_sub, neg_neg, sub_zero] at hm1 hm2
    rw [hm1, hm2, Complex.ofReal_inv, Complex.ofReal_inv]
    ring
  rw [hsplit]
  have hbd1 :
      ‖(v : ℂ)⁻¹ * ∫ s in (-v)..0, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖ ≤
        ω * v := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le]
    have hint_le : ‖∫ s in (-v)..0, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖ ≤
        (ω * v) * |0 - (-v)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [Set.uIoc_of_le (by linarith : -v ≤ 0)] at hs
        have habs : |s| ≤ v := abs_le.mpr ⟨hs.1.le, by linarith [hs.2]⟩
        exact (hexp_lip s).trans (mul_le_mul_of_nonneg_left habs hω_pos.le)
    rw [sub_neg_eq_add, zero_add, abs_of_pos hv] at hint_le
    calc v⁻¹ * ‖∫ s in (-v)..0, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖
        ≤ v⁻¹ * ((ω * v) * v) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ω * v := by field_simp [hv.ne']
  have hbd2 :
      ‖(u : ℂ)⁻¹ * ∫ s in (0 : ℝ)..u, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖ ≤
        ω * u := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu.le]
    have hint_le : ‖∫ s in (0 : ℝ)..u, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖ ≤
        (ω * u) * |u - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [Set.uIoc_of_le hu.le] at hs
        have habs : |s| ≤ u := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        exact (hexp_lip s).trans (mul_le_mul_of_nonneg_left habs hω_pos.le)
    rw [sub_zero, abs_of_pos hu] at hint_le
    calc u⁻¹ * ‖∫ s in (0 : ℝ)..u, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖
        ≤ u⁻¹ * ((ω * u) * u) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ω * u := by field_simp [hu.ne']
  calc ‖((v : ℂ)⁻¹ * ∫ s in (-v)..0, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)) -
        ((u : ℂ)⁻¹ * ∫ s in (0 : ℝ)..u,
          (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1))‖
      ≤ ‖(v : ℂ)⁻¹ * ∫ s in (-v)..0, (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖ +
        ‖(u : ℂ)⁻¹ * ∫ s in (0 : ℝ)..u,
          (Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) - 1)‖ :=
        norm_sub_le _ _
    _ ≤ ω * v + ω * u := add_le_add hbd1 hbd2
    _ = ω * (u + v) := by ring

private lemma diffQuotMultiplier_large_bound {ξ u v : ℝ} (hξ : ξ ≠ 0) (hu : 0 < u) (hv : 0 < v) :
    let ω : ℝ := 2 * Real.pi * |ξ|
    ‖diffQuotMultiplier u v ξ‖ ^ 2 ≤
      2 * min 1 (2 / (ω * v)) ^ 2 + 2 * min 1 (2 / (ω * u)) ^ 2 := by
  intro ω
  have hω_pos : 0 < ω := by
    have : 0 < |ξ| := abs_pos.mpr hξ
    have : 0 < Real.pi := Real.pi_pos
    positivity
  set α : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  have hα_ne : α ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ)) Complex.I_ne_zero
  have hα_norm : ‖α‖ = ω := by
    simp only [α, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, ω]
  have hnorm_term : ∀ (t : ℝ), 0 < t → ∀ z : ℂ, ‖z‖ = 1 →
      ‖((t : ℂ) * α)⁻¹ * (z - 1)‖ ≤ 2 / (ω * t) := by
    intro t ht z hz
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hα_norm]
    have hz1 : ‖z - 1‖ ≤ 2 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
        _ = 1 + 1 := by rw [hz, norm_one]
        _ = 2 := by norm_num
    calc (t * ω)⁻¹ * ‖z - 1‖ ≤ (t * ω)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left hz1 (by positivity)
      _ = 2 / (ω * t) := by ring
  have hterm_le1 : ∀ c d : ℝ, c < d →
      ‖((d - c : ℝ) : ℂ)⁻¹ *
        ∫ s in c..d, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)‖ ≤ 1 := by
    intro c d hcd
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hcd).le]
    have h1 : ‖∫ s in c..d, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)‖ ≤ 1 * |d - c| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]
    rw [one_mul, abs_of_pos (sub_pos.mpr hcd)] at h1
    calc (d - c)⁻¹ * ‖∫ s in c..d, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)‖
        ≤ (d - c)⁻¹ * (d - c) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (sub_pos.mpr hcd).ne'
  have hA : ‖((v : ℂ) * α)⁻¹ * (1 - Complex.exp (α * (-v : ℂ)))‖ ≤ min 1 (2 / (ω * v)) := by
    refine le_min ?_ ?_
    · have heq : ((v : ℂ) * α)⁻¹ * (1 - Complex.exp (α * (-v : ℂ))) =
          ((0 - (-v) : ℝ) : ℂ)⁻¹ *
            ∫ s in (-v)..0, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) := by
        rw [intervalIntegral_exp_fourierPhase hξ (-v) 0]
        change ((v : ℂ) * α)⁻¹ * (1 - Complex.exp (α * (-v : ℂ))) =
          ((0 - (-v) : ℝ) : ℂ)⁻¹ *
            (α⁻¹ * (Complex.exp (α * (0 : ℂ)) - Complex.exp (α * ((-v : ℝ) : ℂ))))
        simp only [zero_sub, neg_neg, mul_zero, Complex.exp_zero, Complex.ofReal_neg]
        have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
        field_simp [hvC, hα_ne]
      rw [heq]
      exact hterm_le1 (-v) 0 (by linarith)
    · have hnorm_exp : ‖Complex.exp (α * (-v : ℂ))‖ = 1 := by
        have heq : α * (-v : ℂ) = ↑(2 * Real.pi * ξ * v) * Complex.I := by
          dsimp [α]; push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [show (1 - Complex.exp (α * (-v : ℂ))) = -(Complex.exp (α * (-v : ℂ)) - 1) by ring,
        mul_neg, norm_neg]
      exact hnorm_term v hv _ hnorm_exp
  have hB : ‖((u : ℂ) * α)⁻¹ * (Complex.exp (α * (u : ℂ)) - 1)‖ ≤ min 1 (2 / (ω * u)) := by
    refine le_min ?_ ?_
    · have heq : ((u : ℂ) * α)⁻¹ * (Complex.exp (α * (u : ℂ)) - 1) =
          ((u - 0 : ℝ) : ℂ)⁻¹ *
            ∫ s in (0 : ℝ)..u, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) := by
        rw [intervalIntegral_exp_fourierPhase hξ 0 u]
        change ((u : ℂ) * α)⁻¹ * (Complex.exp (α * (u : ℂ)) - 1) =
          ((u - 0 : ℝ) : ℂ)⁻¹ *
            (α⁻¹ * (Complex.exp (α * (u : ℂ)) - Complex.exp (α * (0 : ℂ))))
        simp only [sub_zero, mul_zero, Complex.exp_zero]
        have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        field_simp [huC, hα_ne]
      rw [heq]
      exact hterm_le1 0 u hu
    · have hnorm_exp : ‖Complex.exp (α * (u : ℂ))‖ = 1 := by
        have heq : α * (u : ℂ) = ↑(-2 * Real.pi * ξ * u) * Complex.I := by
          dsimp [α]; push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      exact hnorm_term u hu _ hnorm_exp
  have htri : ‖diffQuotMultiplier u v ξ‖ ≤ min 1 (2 / (ω * v)) + min 1 (2 / (ω * u)) := by
    simp only [diffQuotMultiplier_def, ite_eq_right hξ]
    exact (norm_sub_le _ _).trans (add_le_add hA hB)
  have hnonneg1 : 0 ≤ min (1 : ℝ) (2 / (ω * v)) := le_min zero_le_one (by positivity)
  have hnonneg2 : 0 ≤ min (1 : ℝ) (2 / (ω * u)) := le_min zero_le_one (by positivity)
  nlinarith [sq_nonneg (min (1 : ℝ) (2 / (ω * v)) - min 1 (2 / (ω * u))),
    norm_nonneg (diffQuotMultiplier u v ξ)]

/-- Uniform $L^2$ multiplier bound for the difference-quotient kernel in frequency space. -/
theorem lintegral_diffQuotMultiplier_sq_le (ξ : ℝ) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2) ≤
      ENNReal.ofReal 13 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [diffQuotMultiplier_def]
  set ω : ℝ := 2 * Real.pi * |ξ|
  have hω_pos : 0 < ω := by
    have : 0 < |ξ| := abs_pos.mpr hξ
    have : 0 < Real.pi := Real.pi_pos
    positivity
  -- Split `(0, ∞)²` into three pieces: `u + v ≤ ω⁻¹`, and the two `u + v > ω⁻¹` pieces.
  let f₁ : ℝ → ℝ → ℝ≥0∞ := fun u v ↦
    if u ≤ ω⁻¹ ∧ v ≤ ω⁻¹ then ENNReal.ofReal (ω ^ 2) else 0
  let f₂ : ℝ → ℝ → ℝ≥0∞ := fun u v ↦
    if ω⁻¹ < u + v then ENNReal.ofReal (2 * min 1 (2 / (ω * v)) ^ 2 / (u + v) ^ 2) else 0
  let f₃ : ℝ → ℝ → ℝ≥0∞ := fun u v ↦
    if ω⁻¹ < u + v then ENNReal.ofReal (2 * min 1 (2 / (ω * u)) ^ 2 / (u + v) ^ 2) else 0
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ), ∀ v ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2) ≤
        f₁ u v + f₂ u v + f₃ u v := by
    intro u hu v hv
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    by_cases huv : u + v ≤ ω⁻¹
    · have hu_le : u ≤ ω⁻¹ := by linarith
      have hv_le : v ≤ ω⁻¹ := by linarith
      have hbd := diffQuotMultiplier_small_bound hξ hu0 hv0
      have hsq : ‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2 ≤ ω ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos (add_pos hu0 hv0))]
        have hpos : 0 ≤ ω * (u + v) := by positivity
        nlinarith [norm_nonneg (diffQuotMultiplier u v ξ)]
      calc ENNReal.ofReal (‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2)
          ≤ ENNReal.ofReal (ω ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ = f₁ u v := by simp [f₁, hu_le, hv_le]
        _ ≤ f₁ u v + f₂ u v + f₃ u v := le_add_right (le_add_right le_rfl)
    · have huv_gt : ω⁻¹ < u + v := lt_of_not_ge huv
      have hbd := diffQuotMultiplier_large_bound hξ hu0 hv0
      have hdiv : ‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2 ≤
          2 * min 1 (2 / (ω * v)) ^ 2 / (u + v) ^ 2 +
            2 * min 1 (2 / (ω * u)) ^ 2 / (u + v) ^ 2 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right hbd (sq_nonneg _)
      calc ENNReal.ofReal (‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2)
          ≤ ENNReal.ofReal (2 * min 1 (2 / (ω * v)) ^ 2 / (u + v) ^ 2 +
              2 * min 1 (2 / (ω * u)) ^ 2 / (u + v) ^ 2) := ENNReal.ofReal_le_ofReal hdiv
        _ = ENNReal.ofReal (2 * min 1 (2 / (ω * v)) ^ 2 / (u + v) ^ 2) +
            ENNReal.ofReal (2 * min 1 (2 / (ω * u)) ^ 2 / (u + v) ^ 2) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ = f₂ u v + f₃ u v := by simp [f₂, f₃, huv_gt]
        _ ≤ f₁ u v + f₂ u v + f₃ u v := by rw [add_assoc]; exact le_add_self
  have hI₁ : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v ≤ ENNReal.ofReal 1 := by
    have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
        ∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v ≤
          if u ≤ ω⁻¹ then ENNReal.ofReal ω else 0 := by
      intro u _
      by_cases hu : u ≤ ω⁻¹
      · have hstep : ∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v ≤
            ∫⁻ _ in Set.Ioc (0 : ℝ) ω⁻¹, ENNReal.ofReal (ω ^ 2) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun v ↦ ?_
          by_cases hv0 : 0 < v
          · by_cases hv1 : v ≤ ω⁻¹
            · simp [Set.mem_Ioi, Set.mem_Ioc, hv0, hv1, f₁, hu]
            · simp [Set.mem_Ioi, Set.mem_Ioc, hv0, hv1, f₁, hu]
          · simp [Set.mem_Ioi, hv0]
        calc ∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v
            ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) ω⁻¹, ENNReal.ofReal (ω ^ 2) := hstep
          _ = ENNReal.ofReal (ω ^ 2) * volume (Set.Ioc (0 : ℝ) ω⁻¹) := by simp
          _ = ENNReal.ofReal (ω ^ 2) * ENNReal.ofReal ω⁻¹ := by rw [Real.volume_Ioc, sub_zero]
          _ = ENNReal.ofReal (ω ^ 2 * ω⁻¹) := (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal ω := by congr 1; field_simp [hω_pos.ne']
          _ = if u ≤ ω⁻¹ then ENNReal.ofReal ω else 0 := by simp [hu]
      · simp [f₁, hu]
    calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v
        ≤ ∫⁻ u in Set.Ioi (0 : ℝ), (if u ≤ ω⁻¹ then ENNReal.ofReal ω else 0) :=
          setLIntegral_mono' measurableSet_Ioi hinner
      _ = ∫⁻ _ in Set.Ioc (0 : ℝ) ω⁻¹, ENNReal.ofReal ω := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
          congr 1; ext u
          by_cases hu0 : 0 < u <;> by_cases hu1 : u ≤ ω⁻¹ <;>
            simp [Set.mem_Ioi, Set.mem_Ioc, hu0, hu1]
      _ = ENNReal.ofReal ω * ENNReal.ofReal ω⁻¹ := by simp [Real.volume_Ioc]
      _ = ENNReal.ofReal (ω * ω⁻¹) := (ENNReal.ofReal_mul hω_pos.le).symm
      _ = ENNReal.ofReal 1 := by rw [mul_inv_cancel₀ hω_pos.ne']
  have hI_sym : ∀ (g : ℝ → ℝ → ℝ≥0∞),
      (∀ u v, g u v = if ω⁻¹ < u + v then
        ENNReal.ofReal (2 * min 1 (2 / (ω * v)) ^ 2 / (u + v) ^ 2) else 0) →
      ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ), g u v ≤ ENNReal.ofReal 6 := by
    intro g hg
    have hinner : ∀ v ∈ Set.Ioi (0 : ℝ),
        ∫⁻ u in Set.Ioi (0 : ℝ), g u v ≤
          if v ≤ ω⁻¹ then ENNReal.ofReal (2 * ω)
          else ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹ := by
      intro v hv
      have hv_pos : 0 < v := Set.mem_Ioi.mp hv
      by_cases hvle : v ≤ ω⁻¹
      · rw [ite_eq_left hvle]
        have hdom : ∀ u ∈ Set.Ioi (0 : ℝ), g u v ≤
            Set.indicator (Set.Ioi (ω⁻¹ - v))
              (fun u ↦ ENNReal.ofReal 2 * ENNReal.ofReal ((u + v) ^ 2)⁻¹) u := by
          intro u _
          rw [hg u v]
          by_cases huv : ω⁻¹ < u + v
          · have hu_gt : ω⁻¹ - v < u := by linarith
            simp only [huv, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hu_gt)]
            rw [← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_eq_mul_inv]
            have hm : min (1 : ℝ) (2 / (ω * v)) ^ 2 ≤ 1 := by
              have h0 : 0 ≤ min (1 : ℝ) (2 / (ω * v)) := le_min zero_le_one (by positivity)
              have h1 : min (1 : ℝ) (2 / (ω * v)) ≤ 1 := min_le_left _ _
              nlinarith
            have hinv0 : 0 ≤ ((u + v) ^ 2)⁻¹ := by positivity
            nlinarith
          · simp [huv]
        calc ∫⁻ u in Set.Ioi (0 : ℝ), g u v
            ≤ ∫⁻ u in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi (ω⁻¹ - v))
                (fun u ↦ ENNReal.ofReal 2 * ENNReal.ofReal ((u + v) ^ 2)⁻¹) u :=
              setLIntegral_mono' measurableSet_Ioi hdom
          _ ≤ ∫⁻ u : ℝ, Set.indicator (Set.Ioi (ω⁻¹ - v))
                (fun u ↦ ENNReal.ofReal 2 * ENNReal.ofReal ((u + v) ^ 2)⁻¹) u :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal 2 * ∫⁻ u in Set.Ioi (ω⁻¹ - v), ENNReal.ofReal ((u + v) ^ 2)⁻¹ := by
              rw [lintegral_indicator measurableSet_Ioi,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ = ENNReal.ofReal 2 * ENNReal.ofReal (ω⁻¹ - v + v)⁻¹ := by
              rw [lintegral_inv_add_sq_Ioi (by linarith [inv_pos.mpr hω_pos])]
          _ = ENNReal.ofReal (2 * ω) := by
              rw [sub_add_cancel, inv_inv, ← ENNReal.ofReal_mul (by norm_num)]
      · rw [ite_eq_right hvle]
        have hdom : ∀ u ∈ Set.Ioi (0 : ℝ), g u v ≤
            ENNReal.ofReal (8 / (ω ^ 2 * v ^ 2)) * ENNReal.ofReal ((u + v) ^ 2)⁻¹ := by
          intro u _
          rw [hg u v]
          by_cases huv : ω⁻¹ < u + v
          · rw [ite_eq_left huv, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hm : min (1 : ℝ) (2 / (ω * v)) ^ 2 ≤ (2 / (ω * v)) ^ 2 := by
              have h0 : 0 ≤ min (1 : ℝ) (2 / (ω * v)) := le_min zero_le_one (by positivity)
              have h1 : min (1 : ℝ) (2 / (ω * v)) ≤ 2 / (ω * v) := min_le_right _ _
              nlinarith
            have heq : 8 / (ω ^ 2 * v ^ 2) = 2 * (2 / (ω * v)) ^ 2 := by ring
            rw [heq, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          · simp [huv]
        calc ∫⁻ u in Set.Ioi (0 : ℝ), g u v
            ≤ ∫⁻ u in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (8 / (ω ^ 2 * v ^ 2)) * ENNReal.ofReal ((u + v) ^ 2)⁻¹ :=
              setLIntegral_mono' measurableSet_Ioi hdom
          _ = ENNReal.ofReal (8 / (ω ^ 2 * v ^ 2)) *
              ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((u + v) ^ 2)⁻¹ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (8 / (ω ^ 2 * v ^ 2)) * ENNReal.ofReal (0 + v)⁻¹ := by
              rw [lintegral_inv_add_sq_Ioi (by linarith)]
          _ = ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹ := by
              rw [zero_add, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hω_pos.ne', hv_pos.ne']
    have hsplit_v : ∫⁻ v in Set.Ioi (0 : ℝ),
        (if v ≤ ω⁻¹ then ENNReal.ofReal (2 * ω)
          else ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹) ≤
        ENNReal.ofReal 6 := by
      have hle_add : ∀ v ∈ Set.Ioi (0 : ℝ),
          (if v ≤ ω⁻¹ then ENNReal.ofReal (2 * ω)
            else ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹) ≤
          Set.indicator (Set.Ioc 0 ω⁻¹) (fun _ ↦ ENNReal.ofReal (2 * ω)) v +
          Set.indicator (Set.Ioi ω⁻¹)
            (fun v ↦ ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹) v := by
        intro v hv
        by_cases hvle : v ≤ ω⁻¹
        · simp [Set.mem_Ioi.mp hv, hvle]
        · have hvgt : ω⁻¹ < v := lt_of_not_ge hvle
          simp [hvle, hvgt]
      calc ∫⁻ v in Set.Ioi (0 : ℝ),
            (if v ≤ ω⁻¹ then ENNReal.ofReal (2 * ω)
              else ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹)
          ≤ ∫⁻ v in Set.Ioi (0 : ℝ),
              (Set.indicator (Set.Ioc 0 ω⁻¹) (fun _ ↦ ENNReal.ofReal (2 * ω)) v +
               Set.indicator (Set.Ioi ω⁻¹)
                 (fun v ↦ ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹) v) :=
            setLIntegral_mono' measurableSet_Ioi hle_add
        _ ≤ ∫⁻ v : ℝ,
              (Set.indicator (Set.Ioc 0 ω⁻¹) (fun _ ↦ ENNReal.ofReal (2 * ω)) v +
               Set.indicator (Set.Ioi ω⁻¹)
                 (fun v ↦ ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹) v) :=
            setLIntegral_le_lintegral _ _
        _ = (∫⁻ _ in Set.Ioc (0 : ℝ) ω⁻¹, ENNReal.ofReal (2 * ω)) +
            (∫⁻ v in Set.Ioi ω⁻¹, ENNReal.ofReal (8 * ω⁻¹ ^ 2) * ENNReal.ofReal (v ^ 3)⁻¹) := by
            rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
              lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioi]
        _ = ENNReal.ofReal 2 + ENNReal.ofReal 4 := by
            congr 1
            · rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hω_pos.ne']
            · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_inv_cube_Ioi (inv_pos.mpr hω_pos), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hω_pos.ne']; ring
        _ = ENNReal.ofReal 6 := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (setLIntegral_mono' measurableSet_Ioi hinner).trans hsplit_v
  have hf₂_meas : Measurable (Function.uncurry f₂) := by
    have hset : MeasurableSet {p : ℝ × ℝ | ω⁻¹ < p.1 + p.2} :=
      measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
    refine Measurable.ite hset ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_const.min
        (measurable_const.div (measurable_const.mul measurable_snd))).pow_const 2)).div
        ((measurable_fst.add measurable_snd).pow_const 2))
  have hI₂ : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), f₂ u v ≤ ENNReal.ofReal 6 := by
    rw [lintegral_lintegral_swap hf₂_meas.aemeasurable]
    exact hI_sym f₂ (fun _ _ ↦ rfl)
  have hI₃ : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), f₃ u v ≤ ENNReal.ofReal 6 := by
    exact hI_sym (fun v u ↦ f₃ u v) (fun v u ↦ by simp [f₃, add_comm])
  have hf₁_meas : Measurable (Function.uncurry f₁) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ ω⁻¹ ∧ p.2 ≤ ω⁻¹} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite hset measurable_const measurable_const
  have hf₃_meas : Measurable (Function.uncurry f₃) := by
    have hset : MeasurableSet {p : ℝ × ℝ | ω⁻¹ < p.1 + p.2} :=
      measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
    refine Measurable.ite hset ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_const.min
        (measurable_const.div (measurable_const.mul measurable_fst))).pow_const 2)).div
        ((measurable_fst.add measurable_snd).pow_const 2))
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖diffQuotMultiplier u v ξ‖ ^ 2 / (u + v) ^ 2)
      ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), (f₁ u v + f₂ u v + f₃ u v) :=
        setLIntegral_mono' measurableSet_Ioi fun u hu ↦
          setLIntegral_mono' measurableSet_Ioi fun v hv ↦ hpt u hu v hv
    _ = (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v) +
        (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), f₂ u v) +
        (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), f₃ u v) := by
        have hf₁_v : ∀ u : ℝ, Measurable (fun v ↦ f₁ u v) := fun u ↦
          hf₁_meas.comp (measurable_const.prodMk measurable_id)
        have hf₂_v : ∀ u : ℝ, Measurable (fun v ↦ f₂ u v) := fun u ↦
          hf₂_meas.comp (measurable_const.prodMk measurable_id)
        have hf₁₂_v : ∀ u : ℝ, Measurable (fun v ↦ f₁ u v + f₂ u v) := fun u ↦
          (hf₁_v u).add (hf₂_v u)
        have hstep1 : ∀ u : ℝ, ∫⁻ v in Set.Ioi (0 : ℝ), (f₁ u v + f₂ u v + f₃ u v) =
            (∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v) + (∫⁻ v in Set.Ioi (0 : ℝ), f₂ u v) +
            (∫⁻ v in Set.Ioi (0 : ℝ), f₃ u v) := by
          intro u
          rw [lintegral_add_left (hf₁₂_v u), lintegral_add_left (hf₁_v u)]
        simp_rw [hstep1]
        have hF₁ : Measurable (fun u ↦ ∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v) :=
          hf₁_meas.lintegral_prod_right'
        have hF₂ : Measurable (fun u ↦ ∫⁻ v in Set.Ioi (0 : ℝ), f₂ u v) :=
          hf₂_meas.lintegral_prod_right'
        have hF₁₂ : Measurable (fun u ↦ (∫⁻ v in Set.Ioi (0 : ℝ), f₁ u v) +
            ∫⁻ v in Set.Ioi (0 : ℝ), f₂ u v) := hF₁.add hF₂
        rw [lintegral_add_left hF₁₂, lintegral_add_left hF₁]
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 6 + ENNReal.ofReal 6 :=
        add_le_add (add_le_add hI₁ hI₂) hI₃
    _ = ENNReal.ofReal 13 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num


end Complex

end
