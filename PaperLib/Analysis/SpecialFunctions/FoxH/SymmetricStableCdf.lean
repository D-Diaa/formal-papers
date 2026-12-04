module

public import PaperLib.Analysis.SpecialFunctions.FoxH.PrincipalBranch
public import TauCeti.Probability.Distributions.Stable.Cdf

import PaperLib.Analysis.SpecialFunctions.RieszMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Fox $H_{3,3}^{1,2}$ Representation of the Symmetric $\alpha$-Stable Distribution Function

This module establishes the exact Mellin--Barnes / Fox $H_{3,3}^{1,2}$ representation of the
cumulative distribution function of every positive-scale symmetric $\alpha$-stable law
`TauCeti.Probability.stableMeasure α 0 s m` ($\alpha \in (0, 2]$, $s > 0$, $m \in \mathbb{R}$):

1. **Symmetric $\alpha$-stable $H_{3,3}^{1,2}$ parameter vectors and Gamma--cosine reduction**:
   `FoxH.symStableCdfUpperParam`, `FoxH.symStableCdfUpperScale` ($p = 3, n = 2$) and
   `FoxH.symStableCdfLowerParam`, `FoxH.symStableCdfLowerScale` ($q = 3, m = 1$) define the
   upper parameters $(1 - 1/\alpha, 1/\alpha), (0, 1), (1/2, 1/2)$ and lower parameters
   $(0, 1), (1/2, 1/2), (-1, 1)$. On the open unit strip $0 < \mathrm{Re}\,s < 1$, Euler's
   functional equation and reflection formula reduce `foxHKernel` to
   $\Gamma(s)\Gamma((1 - s)/\alpha)\cos(\pi s / 2) / (\pi (1 - s))$, with sector parameter
   $\alpha^* = 1/\alpha > 0$.
2. **Complex Mellin sine integral on $0 < \mathrm{Re}\,s < 1$**:
   `Complex.integral_cpow_sub_two_mul_sin_Ioi` evaluates
   $\int_0^\infty v^{s - 2}\sin v\,dv = \Gamma(s)\cos(\pi s / 2) / (1 - s)$ throughout the open
   unit strip by holomorphic continuation (`MeasureTheory.analyticOnNhd_mellin_verticalStrip`) from
   the real half-line identity `Real.integral_sin_div_rpow_Ioi_eq_Gamma`.
3. **Global Fox $H_{3,3}^{1,2}$ cumulative distribution formula**:
   combining Fourier-cosine density integration on $[0, y] \times (0, \infty)$, the rescaled
   Cahen--Mellin integral for $e^{-t^\alpha}$, Fubini exchange on $(0, \infty) \times \mathbb{R}$,
   reflection symmetry (`stableMeasure_map_neg`), and affine transport
   (`stableMeasure_one_zero_map_affine`), `TauCeti.Probability.cdf_stableMeasure_zero_skew_eq_foxH`
   proves that for all $\alpha \in (0, 2]$, $s > 0$, $m \in \mathbb{R}$, $w \in (0, 1)$, and
   $x \in \mathbb{R}$,
   $$
   F_{\alpha, s, m}(x) = \frac{1}{2} + \frac{x - m}{\alpha s}\,
     \mathrm{Re}\,H_{3,3}^{1,2}\!\left[\left|\frac{x - m}{s}\right|\right]_w,
   $$
   where the $H_{3,3}^{1,2}$-value on $[0, \infty)$ has zero imaginary part, is strictly positive on
   $(0, \infty)$, and specializes at $\alpha = 1$ to $\arctan y / (\pi y)$.

## Main declarations

* `FoxH.symStableCdfUpperParam`, `FoxH.symStableCdfUpperScale`,
  `FoxH.symStableCdfLowerParam`, `FoxH.symStableCdfLowerScale`: exact $H_{3,3}^{1,2}$
  parameter vectors for the symmetric $\alpha$-stable CDF.
* `FoxH.foxHKernel_symStableCdf_eq`, `FoxH.foxHSectorParam_symStableCdf`,
  `FoxH.verticalIntegrable_foxHKernel_symStableCdf`,
  `FoxH.analyticOnNhd_foxH_symStableCdf`, `FoxH.foxH_symStableCdf_im_ofReal_eq_zero`,
  `FoxH.foxH_symStableCdf_ofReal_eq_of_mem_Ioo`: kernel simplification, vertical integrability,
  sectorial analyticity, reality on $[0, \infty)$, and contour-shift invariance on $(0, 1)$.
* `Complex.integrableOn_cpow_sub_two_mul_sin_Ioi`, `Complex.integral_cpow_sub_two_mul_sin_Ioi`:
  complex Mellin sine integral on $0 < \mathrm{Re}\,s < 1$.
* `TauCeti.Probability.cdf_stableMeasure_zero_skew_zero_loc_zero`,
  `TauCeti.Probability.cdf_stableMeasure_one_zero_sub_half_eq_integral`,
  `TauCeti.Probability.cdf_stableMeasure_zero_skew_eq_foxH`,
  `TauCeti.Probability.foxH_symStableCdf_re_pos`,
  `TauCeti.Probability.foxH_symStableCdf_one_eq`: symmetric $\alpha$-stable CDF representation,
  positivity on $(0, \infty)$, and Cauchy ($\alpha = 1$) closed-form evaluation.
-/

public section

open Complex Filter FoxH MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal Interval

namespace FoxH

/-! ### Symmetric $\alpha$-stable $H_{3,3}^{1,2}$ parameters and kernel reduction -/

section ParamsAndKernel

/-- Upper shift parameter vector $(1 - 1/\alpha, 0, 1/2)$ of the $H_{3,3}^{1,2}$ representation of
the symmetric $\alpha$-stable distribution function. -/
noncomputable def symStableCdfUpperParam (α : ℝ) : Fin 3 → ℂ :=
  ![1 - 1 / (α : ℂ), 0, 1 / 2]

/-- Definitional unfolding of `FoxH.symStableCdfUpperParam`. -/
theorem symStableCdfUpperParam_def (α : ℝ) :
    symStableCdfUpperParam α = ![1 - 1 / (α : ℂ), 0, 1 / 2] := by
  rfl

@[simp, grind =]
theorem symStableCdfUpperParam_zero (α : ℝ) :
    symStableCdfUpperParam α 0 = 1 - 1 / (α : ℂ) := by
  rfl

@[simp, grind =]
theorem symStableCdfUpperParam_one (α : ℝ) :
    symStableCdfUpperParam α 1 = 0 := by
  rfl

@[simp, grind =]
theorem symStableCdfUpperParam_two (α : ℝ) :
    symStableCdfUpperParam α 2 = 1 / 2 := by
  rfl

/-- Every entry of `FoxH.symStableCdfUpperParam α` has zero imaginary part. -/
theorem im_symStableCdfUpperParam (α : ℝ) (j : Fin 3) :
    (symStableCdfUpperParam α j).im = 0 := by
  fin_cases j <;> simp

/-- Upper scaling parameter vector $(1/\alpha, 1, 1/2)$ of the $H_{3,3}^{1,2}$ representation of
the symmetric $\alpha$-stable distribution function. -/
noncomputable def symStableCdfUpperScale (α : ℝ) : Fin 3 → ℝ :=
  ![1 / α, 1, 1 / 2]

/-- Definitional unfolding of `FoxH.symStableCdfUpperScale`. -/
theorem symStableCdfUpperScale_def (α : ℝ) :
    symStableCdfUpperScale α = ![1 / α, 1, 1 / 2] := by
  rfl

@[simp, grind =]
theorem symStableCdfUpperScale_zero (α : ℝ) :
    symStableCdfUpperScale α 0 = 1 / α := by
  rfl

@[simp, grind =]
theorem symStableCdfUpperScale_one (α : ℝ) :
    symStableCdfUpperScale α 1 = 1 := by
  rfl

@[simp, grind =]
theorem symStableCdfUpperScale_two (α : ℝ) :
    symStableCdfUpperScale α 2 = 1 / 2 := by
  rfl

/-- Lower shift parameter vector $(0, 1/2, -1)$ of the $H_{3,3}^{1,2}$ representation of the
symmetric $\alpha$-stable distribution function. -/
noncomputable def symStableCdfLowerParam : Fin 3 → ℂ :=
  ![0, 1 / 2, -1]

/-- Definitional unfolding of `FoxH.symStableCdfLowerParam`. -/
theorem symStableCdfLowerParam_def :
    symStableCdfLowerParam = ![0, 1 / 2, -1] := by
  rfl

@[simp, grind =]
theorem symStableCdfLowerParam_zero : symStableCdfLowerParam 0 = 0 := by
  rfl

@[simp, grind =]
theorem symStableCdfLowerParam_one : symStableCdfLowerParam 1 = 1 / 2 := by
  rfl

@[simp, grind =]
theorem symStableCdfLowerParam_two : symStableCdfLowerParam 2 = -1 := by
  rfl

/-- Every entry of `FoxH.symStableCdfLowerParam` has zero imaginary part. -/
theorem im_symStableCdfLowerParam (j : Fin 3) :
    (symStableCdfLowerParam j).im = 0 := by
  fin_cases j <;> simp

/-- Lower scaling parameter vector $(1, 1/2, 1)$ of the $H_{3,3}^{1,2}$ representation of the
symmetric $\alpha$-stable distribution function. -/
noncomputable def symStableCdfLowerScale : Fin 3 → ℝ :=
  ![1, 1 / 2, 1]

/-- Definitional unfolding of `FoxH.symStableCdfLowerScale`. -/
theorem symStableCdfLowerScale_def :
    symStableCdfLowerScale = ![1, 1 / 2, 1] := by
  rfl

@[simp, grind =]
theorem symStableCdfLowerScale_zero : symStableCdfLowerScale 0 = 1 := by
  rfl

@[simp, grind =]
theorem symStableCdfLowerScale_one : symStableCdfLowerScale 1 = 1 / 2 := by
  rfl

@[simp, grind =]
theorem symStableCdfLowerScale_two : symStableCdfLowerScale 2 = 1 := by
  rfl

private lemma fin3_filter_lt_one :
    Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 1) = {0} := by
  ext j; fin_cases j <;> simp

private lemma fin3_filter_lt_two :
    Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 2) = {0, 1} := by
  ext j; fin_cases j <;> simp

private lemma fin3_filter_one_le :
    Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1) = {1, 2} := by
  ext j; fin_cases j <;> simp

private lemma fin3_filter_two_le :
    Finset.univ.filter (fun j : Fin 3 ↦ 2 ≤ j.1) = {2} := by
  ext j; fin_cases j <;> simp

/-- **Gamma--cosine reduction of the symmetric $\alpha$-stable $H_{3,3}^{1,2}$ kernel**: for every
$\alpha \in \mathbb{R}$ and $s \in \mathbb{C}$ in the open unit strip $0 < \mathrm{Re}\,s < 1$,
$$
\Theta_{\alpha}(s) = \frac{\Gamma(s)\,\Gamma((1 - s)/\alpha)\,\cos(\pi s / 2)}{\pi (1 - s)}.
$$ -/
theorem foxHKernel_symStableCdf_eq {α : ℝ} {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    foxHKernel 1 2 (symStableCdfUpperParam α) (symStableCdfUpperScale α)
      symStableCdfLowerParam symStableCdfLowerScale s =
      Gamma s * Gamma ((1 - s) / α) * cos (Real.pi * s / 2) / (Real.pi * (1 - s)) := by
  rw [foxHKernel_apply, fin3_filter_lt_one, fin3_filter_lt_two, fin3_filter_one_le,
    fin3_filter_two_le]
  simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), symStableCdfLowerParam_zero,
    symStableCdfLowerScale_zero, ofReal_one, one_mul, zero_add, symStableCdfUpperParam_zero,
    symStableCdfUpperScale_zero, ofReal_div, symStableCdfUpperParam_one,
    symStableCdfUpperScale_one, sub_zero, symStableCdfLowerParam_one, symStableCdfLowerScale_one,
    ofReal_ofNat, symStableCdfLowerParam_two, symStableCdfLowerScale_two,
    symStableCdfUpperParam_two, symStableCdfUpperScale_two]
  have h_a0 : (1 : ℂ) - (1 - 1 / (α : ℂ)) - 1 / (α : ℂ) * s = (1 - s) / (α : ℂ) := by ring
  have h_b1 : (1 : ℂ) - 1 / 2 - 1 / 2 * s = (1 - s) / 2 := by ring
  have h_b2 : (1 : ℂ) - (-1 : ℂ) - s = (1 - s) + 1 := by ring
  have h_a2 : (1 : ℂ) / 2 + 1 / 2 * s = (1 + s) / 2 := by ring
  rw [h_a0, h_b1, h_b2, h_a2]
  have h1s_re : 0 < (1 - s).re := by simp [hs₁]
  have h1s_ne : 1 - s ≠ 0 := ne_zero_of_re_pos h1s_re
  have hG1s_ne : Gamma (1 - s) ≠ 0 := Gamma_ne_zero_of_re_pos h1s_re
  rw [Gamma_add_one (1 - s) h1s_ne]
  have href : Gamma ((1 + s) / 2) * Gamma ((1 - s) / 2) =
      (Real.pi : ℂ) / cos (Real.pi * s / 2) := by
    have h1 : (1 - s) / 2 = 1 - (1 + s) / 2 := by ring
    have h2 : (Real.pi : ℂ) * ((1 + s) / 2) = Real.pi * s / 2 + Real.pi / 2 := by ring
    rw [h1, Gamma_mul_Gamma_one_sub ((1 + s) / 2), h2, sin_add_pi_div_two]
  have hG_plus_ne : Gamma ((1 + s) / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG_minus_ne : Gamma ((1 - s) / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hprod_ne : Gamma ((1 + s) / 2) * Gamma ((1 - s) / 2) ≠ 0 :=
    mul_ne_zero hG_plus_ne hG_minus_ne
  have hcos_ne : cos (Real.pi * s / 2) ≠ 0 := by
    intro h0
    rw [href, h0, div_zero] at hprod_ne
    exact hprod_ne rfl
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  calc Gamma s * (Gamma ((1 - s) / (α : ℂ)) * Gamma (1 - s)) /
        ((Gamma ((1 - s) / 2) * ((1 - s) * Gamma (1 - s))) * Gamma ((1 + s) / 2))
      = Gamma s * Gamma ((1 - s) / (α : ℂ)) * Gamma (1 - s) /
          ((Gamma ((1 + s) / 2) * Gamma ((1 - s) / 2)) * ((1 - s) * Gamma (1 - s))) := by ring
    _ = Gamma s * Gamma ((1 - s) / (α : ℂ)) * Gamma (1 - s) /
          (((Real.pi : ℂ) / cos (Real.pi * s / 2)) * ((1 - s) * Gamma (1 - s))) := by rw [href]
    _ = Gamma s * Gamma ((1 - s) / (α : ℂ)) * cos (Real.pi * s / 2) /
          ((Real.pi : ℂ) * (1 - s)) := by field_simp

/-- For $\alpha > 0$, the characteristic sector parameter of the symmetric $\alpha$-stable
$H_{3,3}^{1,2}$ kernel equals $1 / \alpha$. -/
theorem foxHSectorParam_symStableCdf {α : ℝ} (hα : 0 < α) :
    foxHSectorParam 1 2 (symStableCdfUpperScale α) symStableCdfLowerScale = 1 / α := by
  rw [foxHSectorParam_of_nonneg 1 2
    (fun j ↦ by
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, symStableCdfUpperScale_zero]; positivity
      · simp
      · simp)
    (fun j ↦ by fin_cases j <;> simp),
    fin3_filter_lt_one, fin3_filter_lt_two, fin3_filter_one_le, fin3_filter_two_le]
  simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), symStableCdfLowerScale_zero,
    symStableCdfUpperScale_zero, symStableCdfUpperScale_one, symStableCdfLowerScale_one,
    symStableCdfLowerScale_two, symStableCdfUpperScale_two]
  ring

private lemma symStableCdf_no_poles_bm {s : ℂ} (hs₀ : 0 < s.re) :
    ∀ j : Fin 3, j.1 < 1 → ∀ k : ℕ,
      symStableCdfLowerParam j + symStableCdfLowerScale j * s ≠ -(k : ℂ) := by
  intro j hj k h
  fin_cases j
  · have hre := congrArg re h
    simp at hre
    linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
  · simp at hj
  · simp at hj

private lemma symStableCdf_no_poles_an {α : ℝ} (hα : 0 < α) {s : ℂ} (hs₁ : s.re < 1) :
    ∀ j : Fin 3, j.1 < 2 → ∀ k : ℕ,
      1 - symStableCdfUpperParam α j - symStableCdfUpperScale α j * s ≠ -(k : ℂ) := by
  intro j hj k h
  fin_cases j
  · dsimp only at h
    rw [Fin.zero_eta] at h
    have heq : (1 : ℂ) - symStableCdfUpperParam α 0 - symStableCdfUpperScale α 0 * s =
        (1 - s) / (α : ℂ) := by
      simp [symStableCdfUpperParam_zero, symStableCdfUpperScale_zero]; ring
    rw [heq] at h
    have hre := congrArg re h
    have hdiv_re : ((1 - s) / (α : ℂ)).re = (1 - s.re) / α := by
      rw [div_ofReal_re, sub_re, one_re]
    rw [hdiv_re] at hre
    simp only [neg_re, natCast_re] at hre
    have hpos : 0 < (1 - s.re) / α := div_pos (by linarith) hα
    linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
  · have hre := congrArg re h
    simp at hre
    linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
  · simp at hj

/-- Vertical integrability of the symmetric $\alpha$-stable $H_{3,3}^{1,2}$ kernel along every line
$\mathrm{Re}\,s = w \in (0, 1)$ for $\alpha > 0$. -/
theorem verticalIntegrable_foxHKernel_symStableCdf {α : ℝ} (hα : 0 < α)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    VerticalIntegrable
      (foxHKernel 1 2 (symStableCdfUpperParam α) (symStableCdfUpperScale α)
        symStableCdfLowerParam symStableCdfLowerScale) w :=
  verticalIntegrable_foxHKernel 1 2 _ _ _ _
    (by rw [foxHSectorParam_symStableCdf hα]; positivity)
    (fun t ↦ symStableCdf_no_poles_bm (by simpa using hw.1))
    (fun t ↦ symStableCdf_no_poles_an hα (by simpa using hw.2))

/-- Sectorial holomorphic continuation of the symmetric $\alpha$-stable $H_{3,3}^{1,2}$ function on
$\{z \in \mathrm{slitPlane} : |\arg z| < \frac{\pi}{2\alpha}\}$ for $\alpha > 0$ and
$w \in (0, 1)$. -/
theorem analyticOnNhd_foxH_symStableCdf {α : ℝ} (hα : 0 < α) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℂ
      (foxH 1 2 (symStableCdfUpperParam α) (symStableCdfUpperScale α)
        symStableCdfLowerParam symStableCdfLowerScale w)
      {z : ℂ | z ∈ slitPlane ∧ |z.arg| < Real.pi / (2 * α)} := by
  have h := analyticOnNhd_foxH 1 2 (symStableCdfUpperParam α) (symStableCdfUpperScale α)
    symStableCdfLowerParam symStableCdfLowerScale (w := w)
    (fun t ↦ symStableCdf_no_poles_bm (by simpa using hw.1))
    (fun t ↦ symStableCdf_no_poles_an hα (by simpa using hw.2))
  rwa [foxHSectorParam_symStableCdf hα,
    show Real.pi / 2 * (1 / α) = Real.pi / (2 * α) by ring] at h

/-- Along the nonnegative real half-line $x \ge 0$, the symmetric $\alpha$-stable $H_{3,3}^{1,2}$
function has zero imaginary part. -/
theorem foxH_symStableCdf_im_ofReal_eq_zero (α w : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (foxH 1 2 (symStableCdfUpperParam α) (symStableCdfUpperScale α)
      symStableCdfLowerParam symStableCdfLowerScale w (x : ℂ)).im = 0 :=
  foxH_im_ofReal_eq_zero_of_nonneg 1 2 _ _
    (im_symStableCdfUpperParam α) im_symStableCdfLowerParam w hx

/-- Contour-shift independence of the symmetric $\alpha$-stable $H_{3,3}^{1,2}$ function on
$x > 0$ across all abscissae $w_1, w_2 \in (0, 1)$ for $\alpha > 0$. -/
theorem foxH_symStableCdf_ofReal_eq_of_mem_Ioo {α : ℝ} (hα : 0 < α)
    {w₁ w₂ x : ℝ} (hw₁ : w₁ ∈ Ioo (0 : ℝ) 1) (hw₂ : w₂ ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) :
    foxH 1 2 (symStableCdfUpperParam α) (symStableCdfUpperScale α)
        symStableCdfLowerParam symStableCdfLowerScale w₁ (x : ℂ) =
      foxH 1 2 (symStableCdfUpperParam α) (symStableCdfUpperScale α)
        symStableCdfLowerParam symStableCdfLowerScale w₂ (x : ℂ) :=
  foxH_ofReal_eq_of_strip 1 2 _ _ _ _
    (by rw [foxHSectorParam_symStableCdf hα]; positivity) hw₁ hw₂ hx
    (fun _ hs₀ _ ↦ symStableCdf_no_poles_bm hs₀)
    (fun _ _ hs₁ ↦ symStableCdf_no_poles_an hα hs₁)

end ParamsAndKernel

/-! ### Complex Mellin sine integral on $0 < \mathrm{Re}\,s < 1$ -/

section MellinSineStrip

private lemma integrableOn_rpow_sub_two_mul_abs_sin_mul_Ioi {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 2) * |Real.sin (y * t)|) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ ↦ ‖Real.sin (y * t) / t ^ (2 - σ)‖) (Ioi 0) volume :=
    (Real.integrableOn_sin_mul_div_rpow_Ioi
      (α := 2 - σ) (by linarith) (by linarith) y).norm
  refine h.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le,
    div_eq_inv_mul, ← Real.rpow_neg ht.le, neg_sub]

/-- For every $s \in \mathbb{C}$ in the open unit strip $0 < \mathrm{Re}\,s < 1$,
$v \mapsto v^{s - 2}\sin v$ is Bochner-integrable on $(0, \infty)$. -/
theorem integrableOn_cpow_sub_two_mul_sin_Ioi {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (s - 2) * Real.sin v) (Ioi 0) := by
  have hreal := integrableOn_rpow_sub_two_mul_abs_sin_mul_Ioi hs₀ hs₁ 1
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ (v : ℂ) ^ (s - 2) * Real.sin v)
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (continuous_ofReal.comp Real.continuous_sin).continuousOn
    exact fun v (hv : 0 < v) ↦
      (continuousAt_ofReal_cpow_const v (s - 2) (Or.inr hv.ne')).continuousWithinAt
  refine hreal.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hv, sub_re, re_ofNat, norm_real, Real.norm_eq_abs,
    one_mul]

private lemma mellin_sin_div_eq_integral_cpow_sub_two (s : ℂ) :
    mellin (fun v : ℝ ↦ ((Real.sin v / v : ℝ) : ℂ)) s =
      ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (s - 2) * Real.sin v := by
  rw [mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
  have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  rw [smul_eq_mul, ofReal_div, div_eq_inv_mul, ← mul_assoc, ← cpow_neg_one,
    ← cpow_add _ _ hv0]
  congr 2
  ring

/-- **Complex Mellin sine integral on the open unit strip**: for every $s \in \mathbb{C}$ with
$0 < \mathrm{Re}\,s < 1$,
$$
\int_0^\infty v^{s - 2}\sin v\,dv = \frac{\Gamma(s)\cos(\pi s / 2)}{1 - s}.
$$ -/
theorem integral_cpow_sub_two_mul_sin_Ioi {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (s - 2) * Real.sin v) =
      Gamma s * cos (Real.pi * s / 2) / (1 - s) := by
  let f : ℝ → ℂ := fun v ↦ ((Real.sin v / v : ℝ) : ℂ)
  let U : Set ℂ := HadamardThreeLines.verticalStrip 0 1
  have hU_pre : IsPreconnected U :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage reCLM.toLinearMap).isPreconnected
  have hf_loc : LocallyIntegrableOn f (Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    exact continuous_ofReal.comp_continuousOn
      (Real.continuous_sin.continuousOn.div continuousOn_id fun v (hv : 0 < v) ↦ hv.ne')
  have hf_top : f =O[atTop] (· ^ (-(1 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hv _).le, Real.rpow_neg_one]
    dsimp only [f]
    rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hv, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hv.le) (Real.abs_sin_le_one v)
  have hf_bot : f =O[𝓝[>] (0 : ℝ)] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    simp only [neg_zero, Real.rpow_zero, Real.norm_eq_abs, abs_one, mul_one]
    dsimp only [f]
    rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hv, div_le_one hv]
    exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hv)
  have hL_an : AnalyticOnNhd ℂ (mellin f) U :=
    MeasureTheory.analyticOnNhd_mellin_verticalStrip hf_loc hf_top hf_bot
  let R : ℂ → ℂ := fun z ↦ Gamma z * cos (Real.pi * z / 2) / (1 - z)
  have hR_an : AnalyticOnNhd ℂ R U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (isOpen_Ioo.preimage continuous_re)
    have hz₀ : 0 < z.re := hz.1
    have hz₁ : z.re < 1 := hz.2
    have hG : DifferentiableAt ℂ Gamma z :=
      differentiableAt_Gamma z fun k hk ↦ by
        have hre := congrArg re hk; simp at hre
        linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
    have h1z : 1 - z ≠ 0 := ne_zero_of_re_pos (by simp [hz₁])
    exact ((hG.mul (by fun_prop)).div (by fun_prop) h1z).differentiableWithinAt
  have h_real : ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 → mellin f (σ : ℂ) = R (σ : ℂ) := by
    intro σ hσ
    rw [mellin_sin_div_eq_integral_cpow_sub_two]
    have hint_cast : (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((σ : ℂ) - 2) * Real.sin v) =
        (((∫ v in Ioi (0 : ℝ), Real.sin v / v ^ (2 - σ)) : ℝ) : ℂ) := by
      have hcongr : (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((σ : ℂ) - 2) * Real.sin v) =
          ∫ v in Ioi (0 : ℝ), ((Real.sin v / v ^ (2 - σ) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
        have hexp : (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hexp, ← ofReal_cpow hv.le, ← ofReal_mul]
        congr 1
        rw [div_eq_inv_mul, ← Real.rpow_neg hv.le, neg_sub]
      rw [hcongr]
      exact integral_ofReal
    rw [hint_cast, Real.integral_sin_div_rpow_Ioi_eq_Gamma (by linarith [hσ.2])
      (by linarith [hσ.1])]
    have hrec : Real.Gamma (1 - (2 - σ)) = -Real.Gamma σ / (1 - σ) := by
      have h1 : 1 - (2 - σ) = σ - 1 := by ring
      have hne : σ - 1 ≠ 0 := by linarith [hσ.2]
      have hg := Real.Gamma_add_one hne
      rw [sub_add_cancel] at hg
      rw [h1]
      have h1s : 1 - σ ≠ 0 := by linarith [hσ.2]
      field_simp [h1s]
      linarith
    have hcos : Real.cos (Real.pi * (2 - σ) / 2) = -Real.cos (Real.pi * σ / 2) := by
      rw [show Real.pi * (2 - σ) / 2 = Real.pi - Real.pi * σ / 2 by ring, Real.cos_pi_sub]
    rw [hrec, hcos]
    have hprod : -Real.Gamma σ / (1 - σ) * -Real.cos (Real.pi * σ / 2) =
        Real.Gamma σ * Real.cos (Real.pi * σ / 2) / (1 - σ) := by ring
    rw [hprod]
    dsimp only [R]
    rw [ofReal_div, ofReal_mul, ← Gamma_ofReal, ofReal_cos, ofReal_div, ofReal_mul, ofReal_ofNat,
      ofReal_sub, ofReal_one]
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), mellin f z = R z := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 / 2 + ((n : ℝ) + 3)⁻¹ : ℝ) : ℂ))
        atTop (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n h ↦ ?_⟩
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div, Nat.cast_add, Nat.cast_ofNat] using
            (tendsto_add_atTop_iff_nat 3).mpr (tendsto_one_div_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0))
        have h0 : Tendsto (fun n : ℕ ↦ 1 / 2 + ((n : ℝ) + 3)⁻¹) atTop (𝓝 (1 / 2)) := by
          simpa only [add_zero] using tendsto_const_nhds.add hinv
        exact (continuous_ofReal.tendsto (1 / 2)).comp h0
      · rw [Set.mem_singleton_iff] at h
        have hr : 1 / 2 + ((n : ℝ) + 3)⁻¹ = 1 / 2 := by exact_mod_cast h
        have hpos : (0 : ℝ) < ((n : ℝ) + 3)⁻¹ := by positivity
        linarith
    refine (Filter.Tendsto.frequently htend)
      ((Filter.Frequently.of_forall fun _ ↦ trivial).mono fun n _ ↦ h_real _ ⟨by positivity, ?_⟩)
    have hle : ((n : ℝ) + 3)⁻¹ ≤ (3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg])
    linarith
  have hmem_half : ((1 / 2 : ℝ) : ℂ) ∈ U := by
    change (0 : ℝ) < (((1 / 2 : ℝ) : ℂ)).re ∧ (((1 / 2 : ℝ) : ℂ)).re < 1
    rw [ofReal_re]
    norm_num
  rw [← mellin_sin_div_eq_integral_cpow_sub_two]
  exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_pre hmem_half hfreq ⟨hs₀, hs₁⟩

end MellinSineStrip

end FoxH

namespace TauCeti.Probability

/-! ### Fox $H_{3,3}^{1,2}$ cumulative distribution formula for symmetric $\alpha$-stable laws -/

section SymmetricStableCdf

/-- At zero skewness and zero location, every positive-scale valid stable law has cumulative
distribution value $1/2$ at the origin. -/
theorem cdf_stableMeasure_zero_skew_zero_loc_zero {α : ℝ} (hα : α ∈ Ioc 0 2)
    {s : ℝ≥0} (hs : 0 < s) :
    cdf (stableMeasure α 0 s 0) 0 = 1 / 2 := by
  let _ := isProbabilityMeasure_stableMeasure hα (by norm_num : |(0 : ℝ)| ≤ 1) s 0
  have hsing : stableMeasure α 0 s 0 {(-0 : ℝ)} = 0 := stableMeasure_singleton hs (-0)
  have hrefl := Measure.cdf_neg_of_measure_singleton_eq_zero
    (μ := stableMeasure α 0 s 0) (x := 0) hsing
  have hneg_eq : (stableMeasure α 0 s 0).neg = stableMeasure α 0 s 0 := by
    rw [Measure.neg_def]
    simp
  rw [hneg_eq, neg_zero] at hrefl
  linarith

private lemma stablePDFReal_one_zero_eq_cos_integral {α : ℝ} (hα : α ∈ Ioc 0 2) (z : ℝ) :
    stablePDFReal α 0 1 0 z =
      Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), Real.cos (t * z) * Real.exp (-t ^ α) := by
  have hα₀ : 0 < α := hα.1
  rw [stablePDFReal_eq hα (by norm_num : |(0 : ℝ)| ≤ 1) 1 0 z]
  have hψ : ∀ t : ℝ, stableCharacteristicExponent α 0 ((1 : ℝ≥0) * t) = ((-|t| ^ α : ℝ) : ℂ) :=
    fun t ↦ Complex.ext (by simp [stableCharacteristicExponent_re hα₀.ne'])
      (by rw [stableCharacteristicExponent_im_eq_mul]; simp)
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-|t| ^ α)) volume := by
    have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα₀ (q := 0)).2 (by norm_num)
    simpa only [Real.rpow_zero, one_mul] using h0
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-(t * z * Complex.I)) *
      Complex.exp ((0 * t : ℝ) * Complex.I + stableCharacteristicExponent α 0 ((1 : ℝ≥0) * t))
  have hg_int : Integrable g volume := by
    refine hint_exp.mono' ?_ (.of_forall fun t ↦ ?_)
    · have hcont : Continuous g := by
        have heq : g = fun t : ℝ ↦
            Complex.exp (-(t * z * Complex.I)) * Complex.exp ((-|t| ^ α : ℝ) : ℂ) := by
          ext t
          dsimp only [g]
          rw [hψ t, zero_mul, Complex.ofReal_zero, zero_mul, zero_add]
        rw [heq]
        refine Continuous.mul (by fun_prop) ?_
        have hpow_c : Continuous (fun t : ℝ ↦ |t| ^ α) :=
          Real.continuous_rpow_const hα₀.le |>.comp continuous_abs
        exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hpow_c.neg)
      exact hcont.aestronglyMeasurable
    · dsimp only [g]
      rw [hψ t, zero_mul, Complex.ofReal_zero, zero_mul, zero_add, norm_mul,
        show -(t * z * Complex.I) = ((-t * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  have hre_int : (∫ t : ℝ, g t).re = ∫ t : ℝ, Real.cos (t * z) * Real.exp (-|t| ^ α) := by
    change Complex.reCLM (∫ t : ℝ, g t) = _
    rw [← Complex.reCLM.integral_comp_comm hg_int]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply, g]
    rw [hψ t, zero_mul, Complex.ofReal_zero, zero_mul, zero_add, ← Complex.ofReal_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show -(t * z * Complex.I) = ((-t * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]
  have heven : (∫ t : ℝ, Real.cos (t * z) * Real.exp (-|t| ^ α)) =
      2 * ∫ t in Ioi (0 : ℝ), Real.cos (t * z) * Real.exp (-t ^ α) := by
    have hcongr : (∫ t : ℝ, Real.cos (t * z) * Real.exp (-|t| ^ α)) =
        ∫ t : ℝ, Real.cos (|t| * z) * Real.exp (-|t| ^ α) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, neg_mul, Real.cos_neg]
    rw [hcongr, integral_comp_abs (f := fun t : ℝ ↦ Real.cos (t * z) * Real.exp (-t ^ α))]
  change (2 * Real.pi)⁻¹ * (∫ t : ℝ, g t).re = _
  rw [hre_int, heven]
  ring

/-- **Fourier-sine integral representation of the standardized symmetric $\alpha$-stable CDF**:
for $\alpha \in (0, 2]$ and $y > 0$,
$$
F_\alpha(y) - \frac{1}{2} = \frac{1}{\pi} \int_0^\infty \frac{\sin(y t)}{t}\,e^{-t^\alpha}\,dt.
$$ -/
theorem cdf_stableMeasure_one_zero_sub_half_eq_integral {α : ℝ} (hα : α ∈ Ioc 0 2)
    {y : ℝ} (hy : 0 < y) :
    cdf (stableMeasure α 0 1 0) y - 1 / 2 =
      Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), Real.sin (y * t) / t * Real.exp (-t ^ α) := by
  have hcdf0 := cdf_stableMeasure_zero_skew_zero_loc_zero hα zero_lt_one
  rw [← hcdf0, cdf_stableMeasure_eq_integral hα (by norm_num : |(0 : ℝ)| ≤ 1) zero_lt_one y,
    cdf_stableMeasure_eq_integral hα (by norm_num : |(0 : ℝ)| ≤ 1) zero_lt_one 0]
  have hunion : Iic (0 : ℝ) ∪ Ioc 0 y = Iic y := Iic_union_Ioc_eq_Iic hy.le
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 y) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  have hpdf_int := integrable_stablePDFReal α 0 1 0
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hpdf_int.integrableOn
    hpdf_int.integrableOn, add_sub_cancel_left]
  have hcongr : (∫ z in Ioc 0 y, stablePDFReal α 0 1 0 z) =
      Real.pi⁻¹ * ∫ z in Ioc 0 y, ∫ t in Ioi (0 : ℝ), Real.cos (t * z) * Real.exp (-t ^ α) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦
      stablePDFReal_one_zero_eq_cos_integral hα z
  rw [hcongr]
  congr 1
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-t ^ α)) (volume.restrict (Ioi 0)) := by
    have h : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ α)) (Ioi 0) volume := by
      simpa only [Real.rpow_zero, one_mul] using
        integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1 : ℝ) < 0) hα.1
    exact h
  have hconst_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 0 y)) := by
    have h : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 y) volume := by
      rw [integrableOn_const_iff]
      exact Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    exact h
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.cos (p.2 * p.1) * Real.exp (-p.2 ^ α)
  have hF_int : Integrable F ((volume.restrict (Ioc 0 y)).prod (volume.restrict (Ioi 0))) := by
    refine (hconst_int.mul_prod hexp_int).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod measurableSet_Ioi)
      refine (Real.continuous_cos.comp (continuous_snd.mul continuous_fst)).continuousOn.mul ?_
      exact Real.continuous_exp.comp_continuousOn
        ((ContinuousOn.rpow_const (s := Ioc 0 y ×ˢ Ioi 0) continuousOn_snd
          fun p hp ↦ Or.inl hp.2.ne').neg)
    · refine .of_forall fun p ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [integral_mul_const, ← intervalIntegral.integral_of_le hy.le]
  have hderiv : ∀ z ∈ uIcc 0 y,
      HasDerivAt (fun u : ℝ ↦ Real.sin (t * u) / t) (Real.cos (t * z)) z := fun z _ ↦
    ((((hasDerivAt_id' z).const_mul t).sin).div_const t).congr_deriv (by field_simp [ht.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 y)]
  simp [mul_comm t y]

private lemma cahen_mellin_exp_neg_rpow {α t w : ℝ} (hα : 0 < α) (ht : 0 < t) (hw : w < 1) :
    (Real.exp (-t ^ α) : ℂ) =
      (2 * Real.pi * α : ℂ)⁻¹ *
        ∫ u : ℝ, Complex.Gamma ((1 - ((w : ℂ) + (u : ℂ) * Complex.I)) / α) *
          (t : ℂ) ^ ((w : ℂ) + (u : ℂ) * Complex.I - 1) := by
  let σ : ℝ := (1 - w) / α
  have hσ : 0 < σ := div_pos (by linarith) hα
  let r : ℝ := t ^ α
  have hr : 0 < r := Real.rpow_pos_of_pos ht α
  have hcm := Complex.integral_cpow_neg_mul_Gamma hσ hr
  have hsub := Measure.integral_comp_mul_left
    (fun v : ℝ ↦ (r : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * Complex.I)) *
      Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)) (-α⁻¹)
  rw [inv_neg, inv_inv, abs_neg, abs_of_pos hα, Complex.real_smul, hcm] at hsub
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint_eq :
      (∫ u : ℝ, Complex.Gamma ((1 - ((w : ℂ) + (u : ℂ) * Complex.I)) / α) *
        (t : ℂ) ^ ((w : ℂ) + (u : ℂ) * Complex.I - 1)) =
      ∫ u : ℝ, (r : ℂ) ^ (-((σ : ℂ) + (((-α⁻¹ * u : ℝ)) : ℂ) * Complex.I)) *
        Complex.Gamma ((σ : ℂ) + (((-α⁻¹ * u : ℝ)) : ℂ) * Complex.I) := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hs_eq : (σ : ℂ) + (((-α⁻¹ * u : ℝ)) : ℂ) * Complex.I =
        (1 - ((w : ℂ) + (u : ℂ) * Complex.I)) / (α : ℂ) := by
      dsimp only [σ]
      push_cast
      field_simp [hαC]
      ring
    have hpow_eq : (r : ℂ) ^ (-((1 - ((w : ℂ) + (u : ℂ) * Complex.I)) / (α : ℂ))) =
        (t : ℂ) ^ ((w : ℂ) + (u : ℂ) * Complex.I - 1) := by
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hlog : Complex.log (r : ℂ) = (α : ℂ) * Complex.log (t : ℂ) := by
        dsimp only [r]
        rw [← Complex.ofReal_log hr.le, Real.log_rpow ht, Complex.ofReal_mul,
          Complex.ofReal_log ht.le]
      rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero ht0, hlog]
      congr 1
      field_simp [hαC]
      ring
    rw [hs_eq, hpow_eq, mul_comm]
  rw [hint_eq, hsub]
  dsimp only [r]
  field_simp [hαC, hpiC]

private lemma cdf_stableMeasure_one_zero_pos_eq_foxH {α : ℝ} (hα : α ∈ Ioc 0 2)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    cdf (stableMeasure α 0 1 0) y =
      1 / 2 + (y / α) *
        (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam α)
          (FoxH.symStableCdfUpperScale α) FoxH.symStableCdfLowerParam
          FoxH.symStableCdfLowerScale w (y : ℂ)).re := by
  have hα₀ : 0 < α := hα.1
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hbase_cast : ((cdf (stableMeasure α 0 1 0) y - 1 / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
        ((Real.sin (y * t) / t : ℝ) : ℂ) * (Real.exp (-t ^ α) : ℂ) := by
    rw [cdf_stableMeasure_one_zero_sub_half_eq_integral hα hy, Complex.ofReal_mul,
      Complex.ofReal_inv]
    congr 1
    have hcongr : (∫ t in Ioi (0 : ℝ),
        ((Real.sin (y * t) / t : ℝ) : ℂ) * (Real.exp (-t ^ α) : ℂ)) =
        ∫ t in Ioi (0 : ℝ), ((Real.sin (y * t) / t * Real.exp (-t ^ α) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; rfl
    rw [hcongr]
    exact integral_ofReal.symm
  let G : ℝ × ℝ → ℂ := fun p ↦
    Complex.Gamma ((1 - ((w : ℂ) + (p.2 : ℂ) * Complex.I)) / α) *
      ((p.1 : ℂ) ^ ((w : ℂ) + (p.2 : ℂ) * Complex.I - 2) * Real.sin (y * p.1))
  have hsub_cm :
      (∫ t in Ioi (0 : ℝ), ((Real.sin (y * t) / t : ℝ) : ℂ) * (Real.exp (-t ^ α) : ℂ)) =
      (2 * Real.pi * α : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, G (t, u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [cahen_mellin_exp_neg_rpow hα₀ ht hw.2, ← mul_assoc,
      mul_comm ((Real.sin (y * t) / t : ℝ) : ℂ) (2 * Real.pi * α : ℂ)⁻¹, mul_assoc,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [G]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpow : ((Real.sin (y * t) / t : ℝ) : ℂ) *
        (t : ℂ) ^ ((w : ℂ) + (u : ℂ) * Complex.I - 1) =
        (t : ℂ) ^ ((w : ℂ) + (u : ℂ) * Complex.I - 2) * Real.sin (y * t) := by
      rw [Complex.ofReal_div, div_eq_inv_mul, mul_assoc, ← Complex.cpow_neg_one,
        mul_left_comm ((t : ℂ) ^ (-1 : ℂ)), ← Complex.cpow_add _ _ ht0]
      have hexp : (-1 : ℂ) + ((w : ℂ) + (u : ℂ) * Complex.I - 1) =
          (w : ℂ) + (u : ℂ) * Complex.I - 2 := by ring
      rw [hexp, mul_comm]
    rw [← mul_assoc, mul_comm ((Real.sin (y * t) / t : ℝ) : ℂ), mul_assoc, hpow]
  have hG_int : Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hg1 : Integrable (fun t : ℝ ↦ t ^ (w - 2) * |Real.sin (y * t)|)
        (volume.restrict (Ioi 0)) :=
      FoxH.integrableOn_rpow_sub_two_mul_abs_sin_mul_Ioi hw.1 hw.2 y
    have hg2 : Integrable
        (fun u : ℝ ↦ ‖Complex.Gamma ((1 - ((w : ℂ) + (u : ℂ) * Complex.I)) / α)‖) volume := by
      let σ : ℝ := (1 - w) / α
      have hσ : 0 < σ := div_pos (by linarith [hw.2]) hα₀
      have hv_int : Integrable (fun v : ℝ ↦ Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I))
          volume := Complex.verticalIntegrable_Gamma fun n hn ↦ by
        linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
      have hcomp := (hv_int.comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero hα₀.ne'))).norm
      refine hcomp.congr (.of_forall fun u ↦ ?_)
      dsimp only
      congr 2
      dsimp only [σ]
      push_cast
      field_simp [hαC]
      ring
    refine (hg1.mul_prod hg2).mono' ?_ ?_
    · rw [Measure.restrict_prod_eq_prod_univ]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod MeasurableSet.univ)
      refine ContinuousOn.mul ?_ ?_
      · intro p _
        have hpos : 0 < (1 - w) / α := div_pos (by linarith [hw.2]) hα₀
        have hd : DifferentiableAt ℂ Complex.Gamma
            ((1 - ((w : ℂ) + (p.2 : ℂ) * Complex.I)) / (α : ℂ)) :=
          Complex.differentiableAt_Gamma _ fun k hk ↦ by
            have hre := congrArg Complex.re hk
            rw [Complex.div_ofReal_re] at hre
            simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
              sub_self, add_zero, Complex.neg_re, Complex.natCast_re] at hre
            linarith [show (0 : ℝ) ≤ k from k.cast_nonneg]
        have harg : Continuous (fun q : ℝ × ℝ ↦
            (1 - ((w : ℂ) + (q.2 : ℂ) * Complex.I)) / (α : ℂ)) := by fun_prop
        exact (ContinuousAt.comp (g := Complex.Gamma)
          (f := fun q : ℝ × ℝ ↦ (1 - ((w : ℂ) + (q.2 : ℂ) * Complex.I)) / (α : ℂ))
          hd.continuousAt harg.continuousAt).continuousWithinAt
      · refine ContinuousOn.mul ?_ ?_
        · intro p hp
          exact (ContinuousAt.cpow
            (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ))
            (g := fun q : ℝ × ℝ ↦ (w : ℂ) + (q.2 : ℂ) * Complex.I - 2)
            (by fun_prop) (by fun_prop)
            (Complex.ofReal_mem_slitPlane.mpr hp.1)).continuousWithinAt
        · exact (Complex.continuous_ofReal.comp
            (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).continuousOn
    · rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)]
        with p ⟨hp1, _⟩
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp1, Complex.norm_real,
        Real.norm_eq_abs]
      have hre : ((w : ℂ) + (p.2 : ℂ) * Complex.I - 2).re = w - 2 := by simp
      rw [hre]
      ring_nf
      exact le_rfl
  have hinner : ∀ u : ℝ,
      (∫ t in Ioi (0 : ℝ), G (t, u)) =
        (y : ℂ) * (y : ℂ) ^ (-((w : ℂ) + (u : ℂ) * Complex.I)) *
          (Complex.Gamma ((w : ℂ) + (u : ℂ) * Complex.I) *
            Complex.Gamma ((1 - ((w : ℂ) + (u : ℂ) * Complex.I)) / α) *
            Complex.cos (Real.pi * ((w : ℂ) + (u : ℂ) * Complex.I) / 2) /
            (Real.pi * (1 - ((w : ℂ) + (u : ℂ) * Complex.I)))) * (Real.pi : ℂ) := by
    intro u
    let s : ℂ := (w : ℂ) + (u : ℂ) * Complex.I
    have hs₀ : 0 < s.re := by simpa [s] using hw.1
    have hs₁ : s.re < 1 := by simpa [s] using hw.2
    dsimp only [G]
    rw [integral_const_mul]
    have hscale := integral_comp_mul_left_Ioi
      (fun v : ℝ ↦ (v : ℂ) ^ (s - 2) * Real.sin v) 0 hy
    rw [mul_zero, Complex.real_smul, Complex.ofReal_inv,
      FoxH.integral_cpow_sub_two_mul_sin_Ioi hs₀ hs₁] at hscale
    have hpull :
        (∫ t in Ioi (0 : ℝ), ((y * t : ℝ) : ℂ) ^ (s - 2) * Real.sin (y * t)) =
        (y : ℂ) ^ (s - 2) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * Real.sin (y * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le ht.le, mul_assoc]
    rw [hpull] at hscale
    have hint_t :
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * Real.sin (y * t)) =
        (y : ℂ) ^ (2 - s) * (y : ℂ)⁻¹ *
          (Complex.Gamma s * Complex.cos (Real.pi * s / 2) / (1 - s)) := by
      have h1 : (y : ℂ) ^ (2 - s) * ((y : ℂ) ^ (s - 2) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * Real.sin (y * t)) =
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * Real.sin (y * t) := by
        rw [← mul_assoc, ← Complex.cpow_add _ _ hyC, show 2 - s + (s - 2) = 0 by ring,
          Complex.cpow_zero, one_mul]
      rw [← h1, hscale]
      ring
    have hy_pow : (y : ℂ) ^ (2 - s) * (y : ℂ)⁻¹ = (y : ℂ) * (y : ℂ) ^ (-s) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hyC,
        show 2 - s + (-1 : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hyC, Complex.cpow_one]
    change Complex.Gamma ((1 - s) / α) *
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * Real.sin (y * t)) = _
    rw [hint_t, hy_pow]
    dsimp only [s]
    field_simp [hpiC]
  have htotal : ((cdf (stableMeasure α 0 1 0) y - 1 / 2 : ℝ) : ℂ) =
      ((y / α : ℝ) : ℂ) *
        FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam α)
          (FoxH.symStableCdfUpperScale α) FoxH.symStableCdfLowerParam
          FoxH.symStableCdfLowerScale w (y : ℂ) := by
    rw [hbase_cast, hsub_cm, integral_integral_swap hG_int,
      FoxH.foxH_ofReal_eq_mellinInv _ _ _ _ _ _ _ hy, mellinInv, Complex.real_smul]
    simp only [smul_eq_mul]
    set J : ℂ := ∫ u : ℝ,
      (y : ℂ) ^ (-((w : ℂ) + (u : ℂ) * Complex.I)) *
        FoxH.foxHKernel 1 2 (FoxH.symStableCdfUpperParam α)
          (FoxH.symStableCdfUpperScale α) FoxH.symStableCdfLowerParam
          FoxH.symStableCdfLowerScale ((w : ℂ) + (u : ℂ) * Complex.I)
    have hcongr_u : (∫ u : ℝ, ∫ t in Ioi (0 : ℝ), G (t, u)) = ((y : ℂ) * (Real.pi : ℂ)) * J := by
      dsimp only [J]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [hinner u, FoxH.foxHKernel_symStableCdf_eq (α := α)
        (by simpa using hw.1) (by simpa using hw.2)]
      ring
    rw [hcongr_u]
    push_cast
    field_simp [hpiC, hαC]
  have hre := congrArg Complex.re htotal
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  linarith

private lemma cdf_stableMeasure_one_zero_eq_foxH {α : ℝ} (hα : α ∈ Ioc 0 2)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    cdf (stableMeasure α 0 1 0) y =
      1 / 2 + (y / α) *
        (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam α)
          (FoxH.symStableCdfUpperScale α) FoxH.symStableCdfLowerParam
          FoxH.symStableCdfLowerScale w (↑|y| : ℂ)).re := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · let _ := isProbabilityMeasure_stableMeasure hα (by norm_num : |(0 : ℝ)| ≤ 1) 1 0
    have hsing : stableMeasure α 0 1 0 {-y} = 0 := stableMeasure_singleton zero_lt_one (-y)
    have hrefl := Measure.cdf_neg_of_measure_singleton_eq_zero
      (μ := stableMeasure α 0 1 0) (x := y) hsing
    have hneg_eq : (stableMeasure α 0 1 0).neg = stableMeasure α 0 1 0 := by
      rw [Measure.neg_def]
      simp
    rw [hneg_eq] at hrefl
    have hpos := cdf_stableMeasure_one_zero_pos_eq_foxH hα hw (neg_pos.mpr hy_neg)
    rw [hrefl, hpos, abs_of_neg hy_neg, neg_div, neg_mul]
    ring
  · rw [cdf_stableMeasure_zero_skew_zero_loc_zero hα zero_lt_one, zero_div, zero_mul, add_zero]
  · rw [abs_of_pos hy_pos]
    exact cdf_stableMeasure_one_zero_pos_eq_foxH hα hw hy_pos

/-- **Fox $H_{3,3}^{1,2}$ cumulative distribution formula for symmetric $\alpha$-stable laws**:
for every shape $\alpha \in (0, 2]$, positive scale $s > 0$, location $m \in \mathbb{R}$,
Mellin--Barnes abscissa $w \in (0, 1)$, and cutoff $x \in \mathbb{R}$,
$$
F_{\alpha, s, m}(x) = \frac{1}{2} + \frac{x - m}{\alpha s}\,
  \mathrm{Re}\,H_{3,3}^{1,2}\!\left[\left|\frac{x - m}{s}\right| \;\middle|\;
  \begin{matrix} (1 - 1/\alpha, 1/\alpha), (0, 1), (1/2, 1/2) \\
                 (0, 1), (1/2, 1/2), (-1, 1) \end{matrix}\right]_w.
$$ -/
theorem cdf_stableMeasure_zero_skew_eq_foxH {α : ℝ} (hα : α ∈ Ioc 0 2)
    {s : ℝ≥0} (hs : 0 < s) (m : ℝ) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    cdf (stableMeasure α 0 s m) x =
      1 / 2 + ((x - m) / (α * s)) *
        (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam α)
          (FoxH.symStableCdfUpperScale α) FoxH.symStableCdfLowerParam
          FoxH.symStableCdfLowerScale w (↑|(x - m) / (s : ℝ)| : ℂ)).re := by
  let _ := isProbabilityMeasure_stableMeasure hα (by norm_num : |(0 : ℝ)| ≤ 1) 1 0
  have hs_real : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hmap := stableMeasure_one_zero_map_affine (α := α) (β := 0) (s := s) (m := m)
  rw [← hmap, Measure.cdf_map _ _ (by fun_prop)]
  have hpre : (fun z : ℝ ↦ m + (s : ℝ) * z) ⁻¹' Iic x = Iic ((x - m) / (s : ℝ)) := by
    ext z
    simp only [mem_preimage, mem_Iic]
    constructor
    · intro hz
      exact (le_div_iff₀ hs_real).mpr (by linarith)
    · intro hz
      have := (le_div_iff₀ hs_real).mp hz
      linarith
  rw [hpre, ← cdf_eq_real, cdf_stableMeasure_one_zero_eq_foxH hα hw ((x - m) / (s : ℝ)),
    div_div, mul_comm (s : ℝ) α]

/-- Strict positivity of the symmetric $\alpha$-stable $H_{3,3}^{1,2}$ function on $(0, \infty)$:
for every $\alpha \in (0, 2]$, $w \in (0, 1)$, and $y > 0$,
`0 < (FoxH.foxH 1 2 ... w (y : ℂ)).re`. -/
theorem foxH_symStableCdf_re_pos {α : ℝ} (hα : α ∈ Ioc 0 2)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    0 < (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam α)
      (FoxH.symStableCdfUpperScale α) FoxH.symStableCdfLowerParam
      FoxH.symStableCdfLowerScale w (y : ℂ)).re := by
  let _ := isProbabilityMeasure_stableMeasure hα (by norm_num : |(0 : ℝ)| ≤ 1) 1 0
  have hsupp : (stableMeasure α 0 1 0).support = univ :=
    support_stableMeasure_of_abs_lt_one hα (by norm_num) zero_lt_one 0
  have hmono : StrictMonoOn (cdf (stableMeasure α 0 1 0)) univ :=
    Measure.strictMonoOn_cdf_of_subset_support _ ordConnected_univ (by rw [hsupp])
  have hlt : cdf (stableMeasure α 0 1 0) 0 < cdf (stableMeasure α 0 1 0) y :=
    hmono (mem_univ 0) (mem_univ y) hy
  rw [cdf_stableMeasure_zero_skew_zero_loc_zero hα zero_lt_one,
    cdf_stableMeasure_one_zero_pos_eq_foxH hα hw hy] at hlt
  have hprod : 0 < (y / α) * (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam α)
      (FoxH.symStableCdfUpperScale α) FoxH.symStableCdfLowerParam
      FoxH.symStableCdfLowerScale w (y : ℂ)).re := by linarith
  exact pos_of_mul_pos_right hprod (div_pos hy hα.1).le

/-- **Cauchy ($\alpha = 1$) closed-form evaluation of $H_{3,3}^{1,2}$**: for every $w \in (0, 1)$
and $y > 0$,
$$
H_{3,3}^{1,2}\!\left[y \;\middle|\;
  \begin{matrix} (0, 1), (0, 1), (1/2, 1/2) \\
                 (0, 1), (1/2, 1/2), (-1, 1) \end{matrix}\right]_w
  = \frac{\arctan y}{\pi y}.
$$ -/
theorem foxH_symStableCdf_one_eq {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y) :
    FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam 1)
      (FoxH.symStableCdfUpperScale 1) FoxH.symStableCdfLowerParam
      FoxH.symStableCdfLowerScale w (y : ℂ) =
      ((Real.arctan y / (Real.pi * y) : ℝ) : ℂ) := by
  have hcdf := cdf_stableMeasure_zero_skew_eq_foxH ⟨zero_lt_one, by norm_num⟩ zero_lt_one 0 hw y
  rw [stableMeasure_one_zero, cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero y] at hcdf
  simp only [sub_zero, NNReal.coe_one, div_one, one_mul, abs_of_pos hy] at hcdf
  have hre : (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam 1)
      (FoxH.symStableCdfUpperScale 1) FoxH.symStableCdfLowerParam
      FoxH.symStableCdfLowerScale w (y : ℂ)).re =
      Real.arctan y / (Real.pi * y) := by
    have hmul : y * (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam 1)
        (FoxH.symStableCdfUpperScale 1) FoxH.symStableCdfLowerParam
        FoxH.symStableCdfLowerScale w (y : ℂ)).re = Real.arctan y / Real.pi := by linarith
    calc (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam 1)
          (FoxH.symStableCdfUpperScale 1) FoxH.symStableCdfLowerParam
          FoxH.symStableCdfLowerScale w (y : ℂ)).re
        = (y * (FoxH.foxH 1 2 (FoxH.symStableCdfUpperParam 1)
            (FoxH.symStableCdfUpperScale 1) FoxH.symStableCdfLowerParam
            FoxH.symStableCdfLowerScale w (y : ℂ)).re) / y := by field_simp [hy.ne']
      _ = Real.arctan y / Real.pi / y := by rw [hmul]
      _ = Real.arctan y / (Real.pi * y) := div_div _ _ _
  rw [← FoxH.ofReal_re_foxH_ofReal_of_nonneg 1 2 _ _
    (FoxH.im_symStableCdfUpperParam 1) FoxH.im_symStableCdfLowerParam w hy.le, hre]

end SymmetricStableCdf

end TauCeti.Probability
