module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polar Modulus and Phase-Ratio Asymptotics of the Truncated Cubic Normal Form

Polar modulus and complex argument asymptotics for the truncated cubic normal-form map
$N_{\mu, c_1}(w) = \mu w + c_1 w^2 \bar{w}$ in the small-amplitude regime
$\|c_1\| \|w\|^2 \le \|\mu\| / 2$, used to verify the radial contraction and angular twist
conditions of the polar graph transform near a Neimark–Sacker bifurcation.

## Main declarations

* `PaperLib.Dynamics.NeimarkSacker.cubicNormalForm`,
  `PaperLib.Dynamics.NeimarkSacker.cubicNormalForm_def`,
  `PaperLib.Dynamics.NeimarkSacker.cubicNormalForm_zero`: truncated cubic normal-form map
  $w \mapsto \mu w + c_1 w^2 \bar{w}$.
* `PaperLib.Dynamics.NeimarkSacker.cubicNormalForm_eq_mul_one_add`,
  `PaperLib.Dynamics.NeimarkSacker.cubicNormalForm_div_mul_eq`,
  `PaperLib.Dynamics.NeimarkSacker.norm_cubicNormalForm_phaseRatio_sub_one`: factorization
  $\mu w (1 + (c_1 / \mu) \|w\|^2)$ and phase-ratio distance estimate.
* `PaperLib.Dynamics.NeimarkSacker.abs_norm_cubicNormalForm_sub_le`: fifth-order polar modulus
  expansion $\bigl|\|\mu w + c_1 w^2 \bar{w}\| - (\|\mu\| \|w\| +
  \mathrm{Re}(\frac{\bar{\mu}}{\|\mu\|} c_1) \|w\|^3)\bigr| \le \frac{\|c_1\|^2}{\|\mu\|}
  \|w\|^5$.
* `PaperLib.Dynamics.NeimarkSacker.abs_arg_cubicNormalForm_phaseRatio_le`,
  `PaperLib.Dynamics.NeimarkSacker.abs_arg_cubicNormalForm_phaseRatio_sub_le`: second- and
  fourth-order complex argument bounds for the phase ratio $N_{\mu, c_1}(w) / (\mu w)$.
-/

public section

namespace PaperLib.Dynamics.NeimarkSacker

open Complex

noncomputable section

/-- The truncated cubic normal-form map $N_{\mu, c_1}(w) = \mu w + c_1 w^2 \bar{w}$. -/
@[expose] def cubicNormalForm (μ c₁ w : ℂ) : ℂ := μ * w + c₁ * w ^ 2 * starRingEnd ℂ w

/-- Definitional expansion of `cubicNormalForm`. -/
lemma cubicNormalForm_def (μ c₁ w : ℂ) :
    cubicNormalForm μ c₁ w = μ * w + c₁ * w ^ 2 * starRingEnd ℂ w := rfl

@[simp, grind =]
lemma cubicNormalForm_zero (μ c₁ : ℂ) : cubicNormalForm μ c₁ 0 = 0 := by simp [cubicNormalForm]

/-- Exact factorization $\mu w + c_1 w^2 \bar{w} = \mu w (1 + (c_1 / \mu) \|w\|^2)$ for
$\mu \ne 0$. -/
theorem cubicNormalForm_eq_mul_one_add {μ : ℂ} (hμ : μ ≠ 0) (c₁ w : ℂ) :
    cubicNormalForm μ c₁ w = μ * w * (1 + (c₁ / μ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
  rw [cubicNormalForm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; field_simp [hμ]

/-- Exact complex phase ratio $(\mu w + c_1 w^2 \bar{w}) / (\mu w) = 1 + (c_1 / \mu) \|w\|^2$ for
$\mu \ne 0$ and $w \ne 0$. -/
theorem cubicNormalForm_div_mul_eq {μ w : ℂ} (hμ : μ ≠ 0) (hw : w ≠ 0) (c₁ : ℂ) :
    cubicNormalForm μ c₁ w / (μ * w) = 1 + (c₁ / μ) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [cubicNormalForm_eq_mul_one_add hμ]; exact mul_div_cancel_left₀ _ (mul_ne_zero hμ hw)

/-- Exact distance of the phase ratio from $1$:
$\|(\mu w + c_1 w^2 \bar{w}) / (\mu w) - 1\| = (\|c_1\| / \|\mu\|) \|w\|^2$. -/
theorem norm_cubicNormalForm_phaseRatio_sub_one {μ w : ℂ} (hμ : μ ≠ 0) (hw : w ≠ 0) (c₁ : ℂ) :
    ‖cubicNormalForm μ c₁ w / (μ * w) - 1‖ = (‖c₁‖ / ‖μ‖) * ‖w‖ ^ 2 := by
  rw [cubicNormalForm_div_mul_eq hμ hw, add_sub_cancel_left, norm_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w‖)]

/-- Polar modulus asymptotic estimate for the truncated cubic normal form:
for $\mu \ne 0$ and $\|c_1\| \|w\|^2 \le \|\mu\| / 2$,
$$\Bigl|\|\mu w + c_1 w^2 \bar{w}\| - \bigl(\|\mu\| \|w\| +
  \mathrm{Re}\bigl(\tfrac{\bar{\mu}}{\|\mu\|} c_1\bigr) \|w\|^3\bigr)\Bigr|
  \le \frac{\|c_1\|^2}{\|\mu\|} \|w\|^5.$$ -/
theorem abs_norm_cubicNormalForm_sub_le {μ c₁ w : ℂ} (hμ : μ ≠ 0)
    (hsmall : ‖c₁‖ * ‖w‖ ^ 2 ≤ ‖μ‖ / 2) :
    |‖cubicNormalForm μ c₁ w‖ -
        (‖μ‖ * ‖w‖ + ((starRingEnd ℂ μ / (‖μ‖ : ℂ)) * c₁).re * ‖w‖ ^ 3)| ≤
      (‖c₁‖ ^ 2 / ‖μ‖) * ‖w‖ ^ 5 := by
  have hμp : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  by_cases hw : w = 0
  · simp [hw]
  set z : ℂ := (c₁ / μ) * ((‖w‖ ^ 2 : ℝ) : ℂ)
  have hz_norm : ‖z‖ = (‖c₁‖ / ‖μ‖) * ‖w‖ ^ 2 := by simp [z]
  have hz_le : ‖z‖ ≤ 1 / 2 := by rw [hz_norm, div_mul_eq_mul_div, div_le_iff₀ hμp]; linarith
  have hz_re : z.re = ((starRingEnd ℂ μ / (‖μ‖ : ℂ)) * c₁).re * (‖w‖ ^ 2 / ‖μ‖) := by
    have hinv : c₁ / μ = (starRingEnd ℂ μ / (‖μ‖ : ℂ)) * c₁ * ((‖μ‖⁻¹ : ℝ) : ℂ) := by
      have hmc : μ * starRingEnd ℂ μ = (‖μ‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hμc : ((‖μ‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hμp.ne'
      rw [Complex.ofReal_inv]; field_simp [hμ, hμc]; linear_combination -c₁ * hmc
    simp only [z, hinv]
    have hmul : (starRingEnd ℂ μ / (‖μ‖ : ℂ)) * c₁ * ((‖μ‖⁻¹ : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ μ / (‖μ‖ : ℂ)) * c₁ * (((‖w‖ ^ 2 / ‖μ‖ : ℝ)) : ℂ) := by
      rw [mul_assoc, ← Complex.ofReal_mul]; congr 2; ring
    rw [hmul, Complex.re_mul_ofReal]
  have h1z_lb : 1 / 2 ≤ ‖(1 : ℂ) + z‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-z)
    simp only [norm_one] at h1; linarith
  have h1re_lb : 1 / 2 ≤ 1 + z.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have hsq_diff : ‖(1 : ℂ) + z‖ ^ 2 - (1 + z.re) ^ 2 = z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]; ring
  have hdiff_le : |‖(1 : ℂ) + z‖ - (1 + z.re)| ≤ ‖z‖ ^ 2 := by
    have hprod : (‖(1 : ℂ) + z‖ - (1 + z.re)) * (‖(1 : ℂ) + z‖ + (1 + z.re)) = z.im ^ 2 := by
      linarith [hsq_diff]
    have hnonneg : 0 ≤ ‖(1 : ℂ) + z‖ - (1 + z.re) := by nlinarith [sq_nonneg z.im]
    rw [abs_of_nonneg hnonneg]
    have him_le : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
      have := Complex.abs_im_le_norm z; nlinarith [abs_nonneg z.im, sq_abs z.im]
    nlinarith
  have hnorm_eq : ‖cubicNormalForm μ c₁ w‖ = ‖μ‖ * ‖w‖ * ‖(1 : ℂ) + z‖ := by
    rw [cubicNormalForm_eq_mul_one_add hμ, norm_mul, norm_mul]
  have hlin_eq : ‖μ‖ * ‖w‖ + ((starRingEnd ℂ μ / (‖μ‖ : ℂ)) * c₁).re * ‖w‖ ^ 3 =
      ‖μ‖ * ‖w‖ * (1 + z.re) := by rw [hz_re]; field_simp [hμp.ne']
  rw [hnorm_eq, hlin_eq, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hμp.le (norm_nonneg w))]
  calc ‖μ‖ * ‖w‖ * |‖(1 : ℂ) + z‖ - (1 + z.re)|
      ≤ ‖μ‖ * ‖w‖ * ‖z‖ ^ 2 := by gcongr
    _ = (‖c₁‖ ^ 2 / ‖μ‖) * ‖w‖ ^ 5 := by rw [hz_norm]; field_simp [hμp.ne']

/-- First-order argument bound for the phase ratio $1 + (c_1 / \mu) \|w\|^2$:
for $\mu \ne 0$, $w \ne 0$, and $\|c_1\| \|w\|^2 \le \|\mu\| / 2$,
$|\arg((\mu w + c_1 w^2 \bar{w}) / (\mu w))| \le \pi (\|c_1\| / \|\mu\|) \|w\|^2$. -/
theorem abs_arg_cubicNormalForm_phaseRatio_le {μ c₁ w : ℂ} (hμ : μ ≠ 0) (hw : w ≠ 0)
    (hsmall : ‖c₁‖ * ‖w‖ ^ 2 ≤ ‖μ‖ / 2) :
    |Complex.arg (cubicNormalForm μ c₁ w / (μ * w))| ≤
      Real.pi * (‖c₁‖ / ‖μ‖) * ‖w‖ ^ 2 := by
  have hμp : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  rw [cubicNormalForm_div_mul_eq hμ hw]
  set z : ℂ := (c₁ / μ) * ((‖w‖ ^ 2 : ℝ) : ℂ)
  have hz_norm : ‖z‖ = (‖c₁‖ / ‖μ‖) * ‖w‖ ^ 2 := by simp [z]
  have hz_le : ‖z‖ ≤ 1 / 2 := by rw [hz_norm, div_mul_eq_mul_div, div_le_iff₀ hμp]; linarith
  have hre_pos : 0 < ((1 : ℂ) + z).re := by
    simp only [add_re, one_re]; linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
  have hsin_lb := Real.mul_abs_le_abs_sin (Complex.abs_arg_le_pi_div_two_iff.mpr hre_pos.le)
  have hsin_eq : Real.sin (Complex.arg ((1 : ℂ) + z)) = z.im / ‖(1 : ℂ) + z‖ := by
    rw [Complex.sin_arg]; simp
  have h1z_lb : 1 / 2 ≤ ‖(1 : ℂ) + z‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-z)
    simp only [norm_one] at h1; linarith
  have hsin_ub : |Real.sin (Complex.arg ((1 : ℂ) + z))| ≤ 2 * ‖z‖ := by
    have hpos : 0 < ‖(1 : ℂ) + z‖ := lt_of_lt_of_le (by norm_num) h1z_lb
    rw [hsin_eq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have him := Complex.abs_im_le_norm z; nlinarith [norm_nonneg z]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfinal : |Complex.arg ((1 : ℂ) + z)| ≤ Real.pi * ‖z‖ := by
    have h1 : 2 / Real.pi * |Complex.arg ((1 : ℂ) + z)| ≤ 2 * ‖z‖ := le_trans hsin_lb hsin_ub
    have h2 : (2 / Real.pi * |Complex.arg ((1 : ℂ) + z)|) * (Real.pi / 2) ≤
        (2 * ‖z‖) * (Real.pi / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hcancel : (2 / Real.pi * |Complex.arg ((1 : ℂ) + z)|) * (Real.pi / 2) =
        |Complex.arg ((1 : ℂ) + z)| := by field_simp [hpi.ne']
    rw [hcancel] at h2; linarith
  simpa [hz_norm, mul_assoc] using hfinal

/-- Sharper asymptotic expansion of the argument of the phase ratio:
for $\mu \ne 0$, $w \ne 0$, and $\|c_1\| \|w\|^2 \le \|\mu\| / 2$,
$$\Bigl|\arg\!\Bigl(\frac{\mu w + c_1 w^2 \bar{w}}{\mu w}\Bigr) -
  \mathrm{Im}(c_1 / \mu) \|w\|^2\Bigr|
  \le (2 + \pi^3 / 6) \Bigl(\frac{\|c_1\|}{\|\mu\|}\Bigr)^2 \|w\|^4.$$ -/
theorem abs_arg_cubicNormalForm_phaseRatio_sub_le {μ c₁ w : ℂ} (hμ : μ ≠ 0) (hw : w ≠ 0)
    (hsmall : ‖c₁‖ * ‖w‖ ^ 2 ≤ ‖μ‖ / 2) :
    |Complex.arg (cubicNormalForm μ c₁ w / (μ * w)) - (c₁ / μ).im * ‖w‖ ^ 2| ≤
      (2 + Real.pi ^ 3 / 6) * (‖c₁‖ / ‖μ‖) ^ 2 * ‖w‖ ^ 4 := by
  have hμp : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  rw [cubicNormalForm_div_mul_eq hμ hw]
  set z : ℂ := (c₁ / μ) * ((‖w‖ ^ 2 : ℝ) : ℂ)
  set θ : ℝ := Complex.arg ((1 : ℂ) + z)
  have hz_norm : ‖z‖ = (‖c₁‖ / ‖μ‖) * ‖w‖ ^ 2 := by simp [z]
  have hz_le : ‖z‖ ≤ 1 / 2 := by rw [hz_norm, div_mul_eq_mul_div, div_le_iff₀ hμp]; linarith
  have hzim : z.im = (c₁ / μ).im * ‖w‖ ^ 2 := by
    simpa only [z] using Complex.im_mul_ofReal (c₁ / μ) (‖w‖ ^ 2)
  have hθ_le : |θ| ≤ Real.pi * ‖z‖ := by
    have h0 := abs_arg_cubicNormalForm_phaseRatio_le hμ hw hsmall
    rw [cubicNormalForm_div_mul_eq hμ hw] at h0
    simpa [θ, z, hz_norm, mul_assoc] using h0
  have hθ_sin : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := by
    rcases lt_trichotomy θ 0 with hneg | hzero | hpos
    · have hp : 0 < -θ := neg_pos.mpr hneg
      have h1 := Real.sin_le hp.le; have hgt := Real.sin_gt_sub_cube hp
      rw [Real.sin_neg] at h1 hgt
      rw [abs_of_nonpos (by linarith : θ - Real.sin θ ≤ 0), abs_of_neg hneg]; linarith
    · rw [hzero]; simp
    · have h1 := Real.sin_le hpos.le; have hgt := Real.sin_gt_sub_cube hpos
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_pos hpos]; linarith
  have h1z_lb : 1 / 2 ≤ ‖(1 : ℂ) + z‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-z)
    simp only [norm_one] at h1; linarith
  have h1z_pos : 0 < ‖(1 : ℂ) + z‖ := lt_of_lt_of_le (by norm_num) h1z_lb
  have hsin_zim : |Real.sin θ - z.im| ≤ 2 * ‖z‖ ^ 2 := by
    have hsin_eq : Real.sin θ = z.im / ‖(1 : ℂ) + z‖ := by simp [θ, Complex.sin_arg]
    rw [hsin_eq]
    have hrew : z.im / ‖(1 : ℂ) + z‖ - z.im = z.im * (1 - ‖(1 : ℂ) + z‖) / ‖(1 : ℂ) + z‖ := by
      field_simp [h1z_pos.ne']
    rw [hrew, abs_div, abs_mul, abs_of_pos h1z_pos, div_le_iff₀ h1z_pos]
    have h1z_diff : |1 - ‖(1 : ℂ) + z‖| ≤ ‖z‖ := by
      simpa [norm_one] using abs_norm_sub_norm_le (1 : ℂ) ((1 : ℂ) + z)
    have hprod : |z.im| * |1 - ‖(1 : ℂ) + z‖| ≤ ‖z‖ * ‖z‖ :=
      mul_le_mul (Complex.abs_im_le_norm z) h1z_diff (abs_nonneg _) (norm_nonneg z)
    nlinarith [sq_nonneg ‖z‖]
  have hcube_le : |θ| ^ 3 / 6 ≤ (Real.pi ^ 3 / 6) * ‖z‖ ^ 2 := by
    have hz3 : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 := by
      calc ‖z‖ ^ 3 = ‖z‖ ^ 2 * ‖z‖ := by ring
        _ ≤ ‖z‖ ^ 2 * 1 := by gcongr; linarith
        _ = ‖z‖ ^ 2 := mul_one _
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    calc |θ| ^ 3 / 6 ≤ (Real.pi * ‖z‖) ^ 3 / 6 := by gcongr
      _ = (Real.pi ^ 3 / 6) * ‖z‖ ^ 3 := by ring
      _ ≤ (Real.pi ^ 3 / 6) * ‖z‖ ^ 2 := by gcongr
  rw [← hzim]
  calc |θ - z.im| = |(θ - Real.sin θ) + (Real.sin θ - z.im)| := by ring_nf
    _ ≤ |θ - Real.sin θ| + |Real.sin θ - z.im| := abs_add_le _ _
    _ ≤ (Real.pi ^ 3 / 6) * ‖z‖ ^ 2 + 2 * ‖z‖ ^ 2 := add_le_add (le_trans hθ_sin hcube_le) hsin_zim
    _ = (2 + Real.pi ^ 3 / 6) * ‖z‖ ^ 2 := by ring
    _ = (2 + Real.pi ^ 3 / 6) * (‖c₁‖ / ‖μ‖) ^ 2 * ‖w‖ ^ 4 := by rw [hz_norm]; ring

end

end PaperLib.Dynamics.NeimarkSacker
