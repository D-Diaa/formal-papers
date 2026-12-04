module

public import PaperLib.Statistics.Nonparametric.GammaKernel.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Gamma Kernel Approximation: Higher Moments, Hille--Feller, $C^2$ Bias, and Lipschitz Bounds

Analytical approximation theorems for Chen's boundary-free Gamma kernel on $[0, \infty)$:
higher centered moments of `gammaKernel` (orders $3$ and $4$ with uniform $O(h^2)$ bound),
pointwise and compact-uniform Hille--Feller approximation under the power-biased Gamma density
`gammaScalePDFReal (p * x / h + 1) (h / p)`, boundary-safe $C^2([0, \infty))$ global extension
`c2ExtensionIci` with automatic boundedness of the first derivative and second-order bias
expansions (scalar and weighted-product forms), and design-point Lipschitz continuity of
`gammaKernel` on interior compact intervals $[a, b] \subset (0, \infty)$ via `Real.digamma`.

## Main declarations

- `ProbabilityTheory.integral_sub_cube_mul_gammaKernel`,
  `ProbabilityTheory.integral_sub_pow_four_mul_gammaKernel`,
  `ProbabilityTheory.exists_pos_integral_sub_pow_four_mul_gammaKernel_le`: exact third and fourth
  centered moments of `gammaKernel` around $x$ and uniform $O(h^2)$ fourth-moment envelope on
  $[0, b] \times (0, h_0]$.
- `ProbabilityTheory.tendsto_integral_mul_gammaScalePDFReal`,
  `ProbabilityTheory.tendsto_integral_mul_gammaScalePDFReal_of_tendsto`,
  `ProbabilityTheory.tendsto_sSup_Icc_abs_integral_mul_gammaScalePDFReal_sub`,
  `ProbabilityTheory.tendsto_sSup_Icc_abs_integral_mul_gammaScalePDFReal_sub_of_tendsto`:
  pointwise and compact-uniform Hille--Feller Gamma approximation theorems.
- `ProbabilityTheory.c2ExtensionIci`, `ProbabilityTheory.contDiff_c2ExtensionIci`,
  `ProbabilityTheory.abs_derivWithin_Ici_le_of_bounded`,
  `ProbabilityTheory.tendsto_div_integral_mul_gammaKernel_sub`,
  `ProbabilityTheory.tendsto_div_integral_mul_gammaKernel_sub_of_tendsto`,
  `ProbabilityTheory.tendsto_div_integral_mul_sub_mul_gammaKernel`,
  `ProbabilityTheory.tendsto_div_integral_mul_sub_mul_gammaKernel_of_tendsto`: boundary-safe
  $C^2([0, \infty))$ extension, first-derivative interpolation bound, and second-order bias
  expansions (scalar and weighted-product forms).
- `ProbabilityTheory.hasDerivAt_gammaKernel_left`,
  `ProbabilityTheory.exists_pos_abs_gammaKernel_sub_le`: design-point derivative formula via
  `Real.digamma` and uniform Lipschitz bound $|K(x, h, y) - K(u, h, y)| \le C |x - u| / \sqrt{h^3}$
  on $[a, b] \subset (0, \infty)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TauCeti
open scoped Topology ContDiff

namespace ProbabilityTheory

/-! ### Higher centered moments of Chen's Gamma kernel -/

/-- Integrability of $y \mapsto g(y) g_{a,b}(y)$ whenever $g$ is Borel measurable on $\mathbb{R}$
and uniformly bounded on $[0, \infty)$. -/
private lemma integrable_mul_gammaScalePDFReal_of_bounded {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ y, 0 ≤ y → |g y| ≤ M) :
    Integrable (fun y ↦ g y * gammaScalePDFReal a b y) volume := by
  refine ((integrable_gammaScalePDFReal ha hb).const_mul M).mono'
    (hg_meas.mul (measurable_gammaScalePDFReal a b)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rcases le_or_gt y 0 with hy | hy
  · rw [gammaScalePDFReal_of_nonpos hy]; simp
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaScalePDFReal_nonneg a b y)]
    exact mul_le_mul_of_nonneg_right (hg_bdd y hy.le) (gammaScalePDFReal_nonneg a b y)

/-- Shifted $n$-th moment expansion of `gammaKernel x h` in terms of centered moments of
`gammaScalePDFReal (x / h + 1) h`. -/
private lemma integral_sub_pow_mul_gammaKernel_eq_sum {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (n : ℕ) :
    ∫ y, (y - x) ^ n * gammaKernel x h y =
      ∑ k ∈ Finset.range (n + 1),
        h ^ (n - k) * (n.choose k : ℝ) *
          ∫ y, (y - (x / h + 1) * h) ^ k * gammaScalePDFReal (x / h + 1) h y := by
  have ha : 0 < x / h + 1 := by positivity
  have hmean : (x / h + 1) * h = x + h := by field_simp [hh.ne']
  have hexp : (fun y ↦ (y - x) ^ n * gammaKernel x h y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1),
        (h ^ (n - k) * (n.choose k : ℝ)) *
          ((y - (x / h + 1) * h) ^ k * gammaScalePDFReal (x / h + 1) h y) := by
    ext y
    rw [gammaKernel_apply, show y - x = (y - (x / h + 1) * h) + h by linarith [hmean],
      add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun k _ ↦
    (integrable_sub_pow_mul_gammaScalePDFReal ha hh ((x / h + 1) * h) k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- Exact third centered moment of Chen's Gamma kernel around $x$:
$\int (y - x)^3 K(x, h, y)\,\mathrm{d}y = (5 x + 6 h) h^2$. -/
theorem integral_sub_cube_mul_gammaKernel {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, (y - x) ^ 3 * gammaKernel x h y = (5 * x + 6 * h) * h ^ 2 := by
  have ha : 0 < x / h + 1 := by positivity
  rw [integral_sub_pow_mul_gammaKernel_eq_sum hx hh 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, one_mul, integral_gammaScalePDFReal_eq_one ha hh,
    integral_sub_mean_mul_gammaScalePDFReal ha hh,
    integral_sub_mean_sq_mul_gammaScalePDFReal ha hh,
    integral_sub_mean_cube_mul_gammaScalePDFReal ha hh]
  norm_num; field_simp [hh.ne']; ring

/-- Exact fourth centered moment of Chen's Gamma kernel around $x$:
$\int (y - x)^4 K(x, h, y)\,\mathrm{d}y = (3 x^2 + 26 x h + 24 h^2) h^2$. -/
theorem integral_sub_pow_four_mul_gammaKernel {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, (y - x) ^ 4 * gammaKernel x h y = (3 * x ^ 2 + 26 * x * h + 24 * h ^ 2) * h ^ 2 := by
  have ha : 0 < x / h + 1 := by positivity
  rw [integral_sub_pow_mul_gammaKernel_eq_sum hx hh 4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, one_mul, integral_gammaScalePDFReal_eq_one ha hh,
    integral_sub_mean_mul_gammaScalePDFReal ha hh,
    integral_sub_mean_sq_mul_gammaScalePDFReal ha hh,
    integral_sub_mean_cube_mul_gammaScalePDFReal ha hh,
    integral_sub_mean_pow_four_mul_gammaScalePDFReal ha hh]
  have hc42 : Nat.choose 4 2 = 6 := rfl
  norm_num [hc42]; field_simp [hh.ne']; ring

/-- Uniform $O(h^2)$ bound for the fourth centered moment of Chen's Gamma kernel over
$x \in [0, b]$ and $h \in (0, h_0]$. -/
theorem exists_pos_integral_sub_pow_four_mul_gammaKernel_le {b h₀ : ℝ}
    (hb : 0 ≤ b) (hh₀ : 0 < h₀) :
    ∃ C > 0, ∀ {x h : ℝ}, 0 ≤ x → x ≤ b → 0 < h → h ≤ h₀ →
      ∫ y, (y - x) ^ 4 * gammaKernel x h y ≤ C * h ^ 2 := by
  refine ⟨3 * b ^ 2 + 26 * b * h₀ + 24 * h₀ ^ 2, by positivity, ?_⟩
  intro x h hx hxb hh hhh₀
  rw [integral_sub_pow_four_mul_gammaKernel hx hh]
  have hpoly : 3 * x ^ 2 + 26 * x * h + 24 * h ^ 2 ≤
      3 * b ^ 2 + 26 * b * h₀ + 24 * h₀ ^ 2 := by
    nlinarith [sq_nonneg (b - x), sq_nonneg (h₀ - h)]
  exact mul_le_mul_of_nonneg_right hpoly (sq_nonneg h)

/-! ### Hille--Feller Gamma approximation (pointwise and compact-uniform) -/

/-- Exact mean-square deviation of the power-biased Gamma density
`gammaScalePDFReal (p * x / h + 1) (h / p)` around $x$:
$\int (y - x)^2 g_{p x / h + 1, h / p}(y)\,\mathrm{d}y = (x / p + 2 h / p^2) h$. -/
private lemma integral_sub_sq_mul_gammaScalePDFReal_power {p x h : ℝ}
    (hp : 0 < p) (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, (y - x) ^ 2 * gammaScalePDFReal (p * x / h + 1) (h / p) y =
      (x / p + 2 * h / p ^ 2) * h := by
  have ha : 0 < p * x / h + 1 := by positivity
  have hb : 0 < h / p := div_pos hh hp
  have hmean : (p * x / h + 1) * (h / p) = x + h / p := by field_simp [hh.ne', hp.ne']
  have hexp : (fun y ↦ (y - x) ^ 2 * gammaScalePDFReal (p * x / h + 1) (h / p) y) =
      fun y ↦ ∑ k ∈ Finset.range 3,
        ((h / p) ^ (2 - k) * ((2 : ℕ).choose k : ℝ)) *
          ((y - (x + h / p)) ^ k * gammaScalePDFReal (p * x / h + 1) (h / p) y) := by
    ext y
    rw [show y - x = (y - (x + h / p)) + h / p by ring, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun k _ ↦
    (integrable_sub_pow_mul_gammaScalePDFReal ha hb (x + h / p) k).const_mul _]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, one_mul, integral_const_mul, ← hmean,
    integral_gammaScalePDFReal_eq_one ha hb,
    integral_sub_mean_mul_gammaScalePDFReal ha hb,
    integral_sub_mean_sq_mul_gammaScalePDFReal ha hb]
  norm_num; field_simp [hh.ne', hp.ne']; ring

/-- Quantitative Hille--Feller Chebyshev estimate splitting $|y - x| < \delta$ versus
$|y - x| \ge \delta$. -/
private lemma abs_integral_mul_gammaScalePDFReal_sub_le {p x h M δ η : ℝ}
    (hp : 0 < p) (hx : 0 ≤ x) (hh : 0 < h) (hM : 0 ≤ M) (hδ : 0 < δ) (hη : 0 ≤ η)
    {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_bdd : ∀ y, 0 ≤ y → |ℓ y| ≤ M)
    (hℓ_loc : ∀ y, 0 ≤ y → |y - x| < δ → |ℓ y - ℓ x| ≤ η) :
    |(∫ y, ℓ y * gammaScalePDFReal (p * x / h + 1) (h / p) y) - ℓ x| ≤
      η + (2 * M / δ ^ 2) * ((x / p + 2 * h / p ^ 2) * h) := by
  set a := p * x / h + 1
  set b := h / p
  have ha : 0 < a := by positivity
  have hb : 0 < b := div_pos hh hp
  have h1 := integral_gammaScalePDFReal_eq_one ha hb
  have hi_ℓ := integrable_mul_gammaScalePDFReal_of_bounded ha hb hℓ_meas hℓ_bdd
  have hi_c := (integrable_gammaScalePDFReal ha hb).const_mul (ℓ x)
  have hi_sq := integrable_sub_pow_mul_gammaScalePDFReal ha hb x 2
  have hsub_fn : (fun y ↦ (ℓ y - ℓ x) * gammaScalePDFReal a b y) =
      fun y ↦ ℓ y * gammaScalePDFReal a b y - ℓ x * gammaScalePDFReal a b y :=
    funext fun y ↦ sub_mul _ _ _
  have hsub : (∫ y, ℓ y * gammaScalePDFReal a b y) - ℓ x =
      ∫ y, (ℓ y - ℓ x) * gammaScalePDFReal a b y := by
    rw [hsub_fn, integral_sub hi_ℓ hi_c, integral_const_mul, h1, mul_one]
  have hpt : ∀ y : ℝ, ‖(ℓ y - ℓ x) * gammaScalePDFReal a b y‖ ≤
      η * gammaScalePDFReal a b y +
        (2 * M / δ ^ 2) * ((y - x) ^ 2 * gammaScalePDFReal a b y) := by
    intro y
    rcases le_or_gt y 0 with hy | hy
    · rw [gammaScalePDFReal_of_nonpos hy]; simp
    · have hg_nn : 0 ≤ gammaScalePDFReal a b y := gammaScalePDFReal_nonneg a b y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
      by_cases hlt : |y - x| < δ
      · have h1le := mul_le_mul_of_nonneg_right (hℓ_loc y hy.le hlt) hg_nn
        have h2nn : 0 ≤ (2 * M / δ ^ 2) * ((y - x) ^ 2 * gammaScalePDFReal a b y) := by
          positivity
        linarith
      · have hsq : 1 ≤ (y - x) ^ 2 / δ ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hδ), ← sq_abs (y - x)]
          exact pow_le_pow_left₀ hδ.le (not_lt.mp hlt) 2
        have h2M : |ℓ y - ℓ x| ≤ 2 * M := by
          linarith [abs_sub (ℓ y) (ℓ x), hℓ_bdd y hy.le, hℓ_bdd x hx]
        have h1nn : 0 ≤ η * gammaScalePDFReal a b y := mul_nonneg hη hg_nn
        have h2le : |ℓ y - ℓ x| * gammaScalePDFReal a b y ≤
            (2 * M / δ ^ 2) * ((y - x) ^ 2 * gammaScalePDFReal a b y) := by
          calc |ℓ y - ℓ x| * gammaScalePDFReal a b y
              ≤ (2 * M) * gammaScalePDFReal a b y := mul_le_mul_of_nonneg_right h2M hg_nn
            _ ≤ (2 * M) * ((y - x) ^ 2 / δ ^ 2) * gammaScalePDFReal a b y := by
                nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * M)]
            _ = (2 * M / δ ^ 2) * ((y - x) ^ 2 * gammaScalePDFReal a b y) := by ring
        linarith
  have hi_diff : Integrable (fun y ↦ (ℓ y - ℓ x) * gammaScalePDFReal a b y) volume :=
    hsub_fn ▸ hi_ℓ.sub hi_c
  have hi_rhs := ((integrable_gammaScalePDFReal ha hb).const_mul η).add
    (hi_sq.const_mul (2 * M / δ ^ 2))
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∫ y, (ℓ y - ℓ x) * gammaScalePDFReal a b y‖
      ≤ ∫ y, ‖(ℓ y - ℓ x) * gammaScalePDFReal a b y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (η * gammaScalePDFReal a b y +
          (2 * M / δ ^ 2) * ((y - x) ^ 2 * gammaScalePDFReal a b y)) :=
        integral_mono hi_diff.norm hi_rhs hpt
    _ = η * (∫ y, gammaScalePDFReal a b y) +
          (2 * M / δ ^ 2) * ∫ y, (y - x) ^ 2 * gammaScalePDFReal a b y := by
        rw [integral_add ((integrable_gammaScalePDFReal ha hb).const_mul η)
          (hi_sq.const_mul (2 * M / δ ^ 2)), integral_const_mul, integral_const_mul]
    _ = η + (2 * M / δ ^ 2) * ((x / p + 2 * h / p ^ 2) * h) := by
        rw [h1, mul_one, integral_sub_sq_mul_gammaScalePDFReal_power hp hx hh]

/-- **Pointwise Hille--Feller Gamma approximation**: for any $p > 0$ and $x \ge 0$, if
$\ell : \mathbb{R} \to \mathbb{R}$ is Borel measurable, uniformly bounded on $[0, \infty)$, and
continuous within $[0, \infty)$ at $x$, then
$\lim_{h \to 0^+} \int \ell(y) g_{p x / h + 1, h / p}(y)\,\mathrm{d}y = \ell(x)$. -/
theorem tendsto_integral_mul_gammaScalePDFReal {p x M : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_bdd : ∀ y, 0 ≤ y → |ℓ y| ≤ M)
    (hℓ_cont : ContinuousWithinAt ℓ (Set.Ici 0) x) :
    Tendsto (fun h ↦ ∫ y, ℓ y * gammaScalePDFReal (p * x / h + 1) (h / p) y) (𝓝[>] 0)
      (𝓝 (ℓ x)) := by
  have hM : 0 ≤ M := (abs_nonneg (ℓ 0)).trans (hℓ_bdd 0 le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ :=
    Metric.continuousWithinAt_iff.mp hℓ_cont (ε / 2) (half_pos hε)
  have hvar_lim : Tendsto (fun h : ℝ ↦ (2 * M / δ ^ 2) * ((x / p + 2 * h / p ^ 2) * h))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ (2 * M / δ ^ 2) * ((x / p + 2 * h / p ^ 2) * h) := by
      fun_prop
    simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hvar_lim.eventually (gt_mem_nhds (half_pos hε))] with h hh hsmall
  rw [Real.dist_eq]
  have hbd := abs_integral_mul_gammaScalePDFReal_sub_le hp hx hh hM hδ (half_pos hε).le hℓ_meas
    hℓ_bdd fun y hy hlt ↦ (hδ_cont hy (by simpa only [Real.dist_eq] using hlt)).le
  linarith

/-- Sequential Hille--Feller Gamma approximation along any positive bandwidth family $h_n \to 0^+$.
-/
theorem tendsto_integral_mul_gammaScalePDFReal_of_tendsto {ι : Type*} {l : Filter ι}
    {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) {p x M : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_bdd : ∀ y, 0 ≤ y → |ℓ y| ≤ M)
    (hℓ_cont : ContinuousWithinAt ℓ (Set.Ici 0) x) :
    Tendsto (fun n ↦ ∫ y, ℓ y * gammaScalePDFReal (p * x / h n + 1) (h n / p) y) l
      (𝓝 (ℓ x)) :=
  (tendsto_integral_mul_gammaScalePDFReal hp hx hℓ_meas hℓ_bdd hℓ_cont).comp hh

/-- **Compact-uniform Hille--Feller Gamma approximation**: for $p > 0$ and $0 \le a \le b$, if
$\ell : \mathbb{R} \to \mathbb{R}$ is Borel measurable, uniformly bounded on $[0, \infty)$, and
continuous on $[0, \infty)$, then
$\sup_{x \in [a, b]} |\int \ell(y) g_{p x / h + 1, h / p}(y)\,\mathrm{d}y - \ell(x)| \to 0$
as $h \to 0^+$. -/
theorem tendsto_sSup_Icc_abs_integral_mul_gammaScalePDFReal_sub {p a b M : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_bdd : ∀ y, 0 ≤ y → |ℓ y| ≤ M) (hℓ_cont : ContinuousOn ℓ (Set.Ici 0)) :
    Tendsto (fun h ↦ sSup ((fun x ↦
      |(∫ y, ℓ y * gammaScalePDFReal (p * x / h + 1) (h / p) y) - ℓ x|) '' Set.Icc a b))
      (𝓝[>] 0) (𝓝 0) := by
  have hM : 0 ≤ M := (abs_nonneg (ℓ 0)).trans (hℓ_bdd 0 le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn ℓ (Set.Icc 0 (b + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hℓ_cont.mono fun y hy ↦ hy.1)
  obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  set δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hvar_lim : Tendsto (fun h : ℝ ↦ (2 * M / δ ^ 2) * ((b / p + 2 * h / p ^ 2) * h))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ (2 * M / δ ^ 2) * ((b / p + 2 * h / p ^ 2) * h) := by
      fun_prop
    simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hvar_lim.eventually (gt_mem_nhds (half_pos hε))] with h hh hsmall
  have hh0 : 0 < h := hh
  have hpt : ∀ x ∈ Set.Icc a b,
      |(∫ y, ℓ y * gammaScalePDFReal (p * x / h + 1) (h / p) y) - ℓ x| ≤
        ε / 2 + (2 * M / δ ^ 2) * ((b / p + 2 * h / p ^ 2) * h) := by
    intro x hx
    have hx0 : 0 ≤ x := ha.trans hx.1
    have hloc : ∀ y, 0 ≤ y → |y - x| < δ → |ℓ y - ℓ x| ≤ ε / 2 := fun y hy hlt ↦ by
      have hy1 : y ≤ b + 1 := by
        linarith [(le_abs_self (y - x)).trans_lt (hlt.trans_le (min_le_right _ _)), hx.2]
      have hval := hδ₀_uc y ⟨hy, hy1⟩ x ⟨hx0, by linarith [hx.2]⟩
        (by rw [Real.dist_eq]; exact hlt.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at hval; exact hval.le
    have hbd := abs_integral_mul_gammaScalePDFReal_sub_le hp hx0 hh0 hM hδ (half_pos hε).le
      hℓ_meas hℓ_bdd hloc
    have hxb : (x / p + 2 * h / p ^ 2) * h ≤ (b / p + 2 * h / p ^ 2) * h :=
      mul_le_mul_of_nonneg_right
        (add_le_add_left (div_le_div_of_nonneg_right hx.2 hp.le) _) hh0.le
    linarith [mul_le_mul_of_nonneg_left hxb (show 0 ≤ 2 * M / δ ^ 2 by positivity)]
  have hne : ((fun x ↦ |(∫ y, ℓ y * gammaScalePDFReal (p * x / h + 1) (h / p) y) - ℓ x|) ''
      Set.Icc a b).Nonempty := ⟨_, ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
  have hbdd : BddAbove ((fun x ↦
      |(∫ y, ℓ y * gammaScalePDFReal (p * x / h + 1) (h / p) y) - ℓ x|) '' Set.Icc a b) :=
    ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx⟩
  have hle := csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx)
  have hnn : 0 ≤ sSup ((fun x ↦
      |(∫ y, ℓ y * gammaScalePDFReal (p * x / h + 1) (h / p) y) - ℓ x|) '' Set.Icc a b) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-- Sequential compact-uniform Hille--Feller Gamma approximation along any positive bandwidth
family $h_n \to 0^+$. -/
theorem tendsto_sSup_Icc_abs_integral_mul_gammaScalePDFReal_sub_of_tendsto {ι : Type*}
    {l : Filter ι} {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) {p a b M : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ_bdd : ∀ y, 0 ≤ y → |ℓ y| ≤ M) (hℓ_cont : ContinuousOn ℓ (Set.Ici 0)) :
    Tendsto (fun n ↦ sSup ((fun x ↦
      |(∫ y, ℓ y * gammaScalePDFReal (p * x / h n + 1) (h n / p) y) - ℓ x|) '' Set.Icc a b))
      l (𝓝 0) :=
  (tendsto_sSup_Icc_abs_integral_mul_gammaScalePDFReal_sub hp ha hab
    hℓ_meas hℓ_bdd hℓ_cont).comp hh

/-! ### Boundary-safe $C^2([0, \infty))$ extension and second-order bias expansions -/

/-- Canonical $C^2(\mathbb{R})$ extension of a $C^2([0, \infty))$ function
$g : \mathbb{R} \to \mathbb{R}$ by its second-order right-hand Taylor jet at $0$ on
$(-\infty, 0)$. -/
def c2ExtensionIci (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then g x
  else g 0 + derivWithin g (Set.Ici 0) 0 * x + iteratedDerivWithin 2 g (Set.Ici 0) 0 / 2 * x ^ 2

/-- Unfolding lemma for `c2ExtensionIci`. -/
lemma c2ExtensionIci_def (g : ℝ → ℝ) :
    c2ExtensionIci g = fun x ↦
      if 0 ≤ x then g x
      else g 0 + derivWithin g (Set.Ici 0) 0 * x +
        iteratedDerivWithin 2 g (Set.Ici 0) 0 / 2 * x ^ 2 :=
  rfl

/-- Pointwise evaluation of `c2ExtensionIci`. -/
lemma c2ExtensionIci_apply (g : ℝ → ℝ) (x : ℝ) :
    c2ExtensionIci g x =
      if 0 ≤ x then g x
      else g 0 + derivWithin g (Set.Ici 0) 0 * x +
        iteratedDerivWithin 2 g (Set.Ici 0) 0 / 2 * x ^ 2 :=
  rfl

/-- On $[0, \infty)$, `c2ExtensionIci g` agrees identically with $g$. -/
@[simp] lemma c2ExtensionIci_eq_of_nonneg (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    c2ExtensionIci g x = g x := by
  rw [c2ExtensionIci_apply, ite_eq_left hx]

/-- On $(-\infty, 0]$, `c2ExtensionIci g` agrees with the quadratic Taylor jet of $g$ at $0$. -/
lemma c2ExtensionIci_eq_of_nonpos (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    c2ExtensionIci g x =
      g 0 + derivWithin g (Set.Ici 0) 0 * x +
        iteratedDerivWithin 2 g (Set.Ici 0) 0 / 2 * x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [c2ExtensionIci_eq_of_nonneg g le_rfl]; simp
  · rw [c2ExtensionIci_apply, ite_eq_right (not_le.mpr hlt)]

/-- Pasting continuous left and right pieces matching at $0$ yields a globally continuous
function on $\mathbb{R}$. -/
private lemma continuous_paste_zero {f l : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hl : Continuous l) (h0 : l 0 = f 0) :
    Continuous fun x ↦ if 0 ≤ x then f x else l x := by
  set F : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else l x
  have hR : EqOn F f (Set.Ici 0) := fun x hx ↦ ite_eq_left hx
  have hL : EqOn F l (Set.Iic 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simpa [F] using h0.symm
    · exact ite_eq_right (not_le.mpr hlt)
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact hl.continuousAt.congr (eventuallyEq_of_mem (Iic_mem_nhds hlt) hL).symm
  · have h1 := hl.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem
      (eventuallyEq_of_mem self_mem_nhdsWithin hL) self_mem_Iic
    have h2 := (hf 0 self_mem_Ici).congr_of_eventuallyEq_of_mem
      (eventuallyEq_of_mem self_mem_nhdsWithin hR) self_mem_Ici
    have hu := h1.union h2
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
  · exact ((hf x hgt.le).continuousAt (Ici_mem_nhds hgt)).congr
      (eventuallyEq_of_mem (Ici_mem_nhds hgt) hR).symm

/-- Pasting differentiable left and right pieces whose values and derivatives match at $0$ yields
a globally differentiable function with the pasted derivative. -/
private lemma hasDerivAt_paste_zero {f f' l l' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ici 0) x)
    (hl : ∀ x : ℝ, HasDerivAt l (l' x) x)
    (h0 : l 0 = f 0) (h0' : l' 0 = f' 0) (x : ℝ) :
    HasDerivAt (fun t ↦ if 0 ≤ t then f t else l t) (if 0 ≤ x then f' x else l' x) x := by
  set F : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else l t
  have hR : EqOn F f (Set.Ici 0) := fun t ht ↦ ite_eq_left ht
  have hL : EqOn F l (Set.Iic 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simpa [F] using h0.symm
    · exact ite_eq_right (not_le.mpr hlt)
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [ite_eq_right (not_le.mpr hlt)]
    exact (hl x).congr_of_eventuallyEq (eventuallyEq_of_mem (Iic_mem_nhds hlt) hL)
  · rw [ite_eq_left le_rfl]
    have hleft : HasDerivWithinAt F (f' 0) (Set.Iic 0) 0 :=
      h0' ▸ (hl 0).hasDerivWithinAt.congr_of_mem hL self_mem_Iic
    have hright : HasDerivWithinAt F (f' 0) (Set.Ici 0) 0 :=
      (hf 0 self_mem_Ici).congr_of_mem hR self_mem_Ici
    have hu := hleft.union hright
    rw [Set.Iic_union_Ici] at hu
    exact hu.hasDerivAt Filter.univ_mem
  · rw [ite_eq_left hgt.le]
    exact ((hf x hgt.le).congr_of_mem hR hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- If $g$ is $C^2$ on $[0, \infty)$, then `c2ExtensionIci g` is globally $C^2$ on $\mathbb{R}$. -/
theorem contDiff_c2ExtensionIci {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) :
    ContDiff ℝ 2 (c2ExtensionIci g) := by
  set g1 : ℝ → ℝ := derivWithin g (Set.Ici 0)
  set g2 : ℝ → ℝ := iteratedDerivWithin 2 g (Set.Ici 0)
  set l0 : ℝ → ℝ := fun x ↦ g 0 + g1 0 * x + g2 0 / 2 * x ^ 2
  set l1 : ℝ → ℝ := fun x ↦ g1 0 + g2 0 * x
  set l2 : ℝ → ℝ := fun _ ↦ g2 0
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hg1_cont : ContDiffOn ℝ 1 g1 (Set.Ici 0) := hg.derivWithin hu (by norm_num)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g1 x) (Set.Ici 0) x :=
    fun x hx ↦ (hg.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hg1_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g1 (g2 x) (Set.Ici 0) x := by
    intro x hx
    have hEq : g2 x = derivWithin g1 (Set.Ici 0) x := by
      dsimp only [g1, g2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [hEq]; exact (hg1_cont.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hg2_cont : ContinuousOn g2 (Set.Ici 0) :=
    hg.continuousOn_iteratedDerivWithin (by norm_num) hu
  have hl0_deriv : ∀ x : ℝ, HasDerivAt l0 (l1 x) x := fun x ↦
    (((hasDerivAt_const x (g 0)).add ((hasDerivAt_id x).const_mul (g1 0))).add
      ((hasDerivAt_pow 2 x).const_mul (g2 0 / 2))).congr_deriv (by dsimp only [l1]; ring)
  have hl1_deriv : ∀ x : ℝ, HasDerivAt l1 (l2 x) x := fun x ↦
    ((hasDerivAt_const x (g1 0)).add ((hasDerivAt_id x).const_mul (g2 0))).congr_deriv
      (by dsimp only [l2]; ring)
  set F1 : ℝ → ℝ := fun x ↦ if 0 ≤ x then g1 x else l1 x
  set F2 : ℝ → ℝ := fun x ↦ if 0 ≤ x then g2 x else l2 x
  have hF0_deriv : ∀ x : ℝ, HasDerivAt (c2ExtensionIci g) (F1 x) x := fun x ↦
    hasDerivAt_paste_zero hg_deriv hl0_deriv (by simp [l0]) (by simp [l1]) x
  have hF1_deriv : ∀ x : ℝ, HasDerivAt F1 (F2 x) x := fun x ↦
    hasDerivAt_paste_zero hg1_deriv hl1_deriv (by simp [l1]) (by simp [l2]) x
  have hF2_cont : Continuous F2 := continuous_paste_zero hg2_cont continuous_const rfl
  have hF1_c1 : ContDiff ℝ 1 F1 :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hF1_deriv x).differentiableAt,
      by simpa only [funext fun x ↦ (hF1_deriv x).deriv] using hF2_cont⟩
  have hF0_eq : deriv (c2ExtensionIci g) = F1 := funext fun x ↦ (hF0_deriv x).deriv
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hF0_deriv x).differentiableAt, by norm_num, ?_⟩
  rw [hF0_eq]; exact hF1_c1

/-- On $[0, \infty)$, the derivative of `c2ExtensionIci g` agrees with `derivWithin g (Ici 0)`. -/
lemma deriv_c2ExtensionIci_of_nonneg {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    deriv (c2ExtensionIci g) x = derivWithin g (Set.Ici 0) x := by
  have hdiff : DifferentiableAt ℝ (c2ExtensionIci g) x :=
    ((contDiff_c2ExtensionIci hg).differentiable (by norm_num)) x
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)]
  exact derivWithin_congr (fun y hy ↦ c2ExtensionIci_eq_of_nonneg g hy)
    (c2ExtensionIci_eq_of_nonneg g hx)

/-- On $[0, \infty)$, the second derivative of `c2ExtensionIci g` agrees with
`iteratedDerivWithin 2 g (Ici 0)`. -/
lemma iteratedDeriv_two_c2ExtensionIci_of_nonneg {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDeriv 2 (c2ExtensionIci g) x = iteratedDerivWithin 2 g (Set.Ici 0) x := by
  have hExt := contDiff_c2ExtensionIci hg
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hc1 : ContDiff ℝ 1 (deriv (c2ExtensionIci g)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hExt).2.2
  have hdiff : DifferentiableAt ℝ (deriv (c2ExtensionIci g)) x :=
    hc1.differentiable (by norm_num) x
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)]
  exact derivWithin_congr (fun y hy ↦ deriv_c2ExtensionIci_of_nonneg hg hy)
    (deriv_c2ExtensionIci_of_nonneg hg hx)

/-- First-order Taylor polynomial of `c2ExtensionIci g` at $x \ge 0$. -/
private lemma taylorWithinEval_one_c2ExtensionIci {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    taylorWithinEval (c2ExtensionIci g) 1 Set.univ x y =
      g x + derivWithin g (Set.Ici 0) x * (y - x) := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_one, c2ExtensionIci_eq_of_nonneg g hx, deriv_c2ExtensionIci_of_nonneg hg hx]
  norm_num; ring

/-- Fixed-step first-derivative interpolation bound on $[0, \infty)$ (a unit-step instance of
the Landau--Kolmogorov inequality): if $g \in C^2([0, \infty))$ satisfies $|g(y)| \le M_0$
and $|g''(y)| \le M_2$ for all $y \ge 0$, then $|g'(x)| \le 2 M_0 + M_2 / 2$ for every
$x \ge 0$. -/
theorem abs_derivWithin_Ici_le_of_bounded {g : ℝ → ℝ} {M₀ M₂ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hM₀ : ∀ y, 0 ≤ y → |g y| ≤ M₀)
    (hM₂ : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 g (Set.Ici 0) y| ≤ M₂)
    {x : ℝ} (hx : 0 ≤ x) :
    |derivWithin g (Set.Ici 0) x| ≤ 2 * M₀ + M₂ / 2 := by
  have hG : ContDiff ℝ 2 (c2ExtensionIci g) := contDiff_c2ExtensionIci hg
  have hTaylor := TauCeti.abs_sub_taylorWithinEval_le (f := c2ExtensionIci g) (n := 1) (M := M₂)
    (x₀ := x) (x := x + 1) (fun _ _ ↦ hG.contDiffAt) (fun t ht ↦ by
      have ht0 : 0 ≤ t := by rw [uIoo_of_le (by linarith)] at ht; linarith [ht.1]
      rw [iteratedDeriv_two_c2ExtensionIci_of_nonneg hg ht0]; exact hM₂ t ht0)
  rw [taylorWithinEval_one_c2ExtensionIci hg hx, c2ExtensionIci_eq_of_nonneg g (by linarith),
    add_sub_cancel_left, mul_one, abs_one, one_pow, mul_one,
    show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] at hTaylor
  have hdiff : |g (x + 1) - g x| ≤ 2 * M₀ := by
    linarith [abs_sub (g (x + 1)) (g x), hM₀ (x + 1) (by linarith), hM₀ x hx]
  have htri : |derivWithin g (Set.Ici 0) x| ≤
      |g (x + 1) - g x| + |g (x + 1) - (g x + derivWithin g (Set.Ici 0) x)| := by
    convert abs_sub (g (x + 1) - g x) (g (x + 1) - (g x + derivWithin g (Set.Ici 0) x)) using 2
    ring
  linarith

/-- **Second-order bias expansion for Chen's Gamma kernel**: if $g : \mathbb{R} \to \mathbb{R}$ is
Borel measurable, $C^2$ on $[0, \infty)$, and both $g$ and $g''$ are uniformly bounded on
$[0, \infty)$, then for every $x \ge 0$,
$\lim_{h \to 0^+} h^{-1}(\int g(y) K(x, h, y)\,\mathrm{d}y - g(x)) = g'(x) + \frac{x}{2} g''(x)$,
with derivatives taken within $[0, \infty)$. -/
theorem tendsto_div_integral_mul_gammaKernel_sub {g : ℝ → ℝ} {M₀ M₂ x : ℝ}
    (hx : 0 ≤ x) (hg_meas : Measurable g) (hg_c2 : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hM₀ : ∀ y, 0 ≤ y → |g y| ≤ M₀)
    (hM₂ : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 g (Set.Ici 0) y| ≤ M₂) :
    Tendsto (fun h ↦ ((∫ y, g y * gammaKernel x h y) - g x) / h) (𝓝[>] 0)
      (𝓝 (derivWithin g (Set.Ici 0) x + x / 2 * iteratedDerivWithin 2 g (Set.Ici 0) x)) := by
  have hG : ContDiff ℝ 2 (c2ExtensionIci g) := contDiff_c2ExtensionIci hg_c2
  set g1 := derivWithin g (Set.Ici 0) x
  set g2 := iteratedDerivWithin 2 g (Set.Ici 0) x
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 le_rfl)
  have hR_bdd : ∀ y, 0 ≤ y → |g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)| ≤
      M₂ * (y - x) ^ 2 := by
    intro y hy
    have hT := TauCeti.abs_sub_taylorWithinEval_le (f := c2ExtensionIci g) (n := 1) (M := M₂)
      (x₀ := x) (x := y) (fun _ _ ↦ hG.contDiffAt) (fun t ht ↦ by
        have ht0 : 0 ≤ t := by
          rcases le_total x y with hxy | hyx
          · rw [uIoo_of_le hxy] at ht; linarith [ht.1]
          · rw [uIoo_of_ge hyx] at ht; linarith [ht.1]
        rw [iteratedDeriv_two_c2ExtensionIci_of_nonneg hg_c2 ht0]; exact hM₂ t ht0)
    rw [taylorWithinEval_one_c2ExtensionIci hg_c2 hx, c2ExtensionIci_eq_of_nonneg g hy, sq_abs,
      show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] at hT
    have h2 : |g2 / 2 * (y - x) ^ 2| ≤ M₂ / 2 * (y - x) ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hM₂ x hx) (by norm_num)) (sq_nonneg _)
    have htri : |g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)| ≤
        |g y - (g x + g1 * (y - x))| + |g2 / 2 * (y - x) ^ 2| := by
      convert abs_sub (g y - (g x + g1 * (y - x))) (g2 / 2 * (y - x) ^ 2) using 2; ring
    linarith
  have h_decomp : ∀ {h : ℝ}, 0 < h →
      (∫ y, (g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) * gammaKernel x h y) =
        ((∫ y, g y * gammaKernel x h y) - g x) - h * (g1 + g2 / 2 * (x + 2 * h)) := by
    intro h hh
    have hi_g : Integrable (fun y ↦ g y * gammaKernel x h y) volume :=
      integrable_mul_gammaScalePDFReal_of_bounded (a := x / h + 1) (b := h)
        (by positivity) hh hg_meas hM₀
    have hi0 := integrable_gammaKernel hx hh
    have hi1 : Integrable (fun y ↦ (y - x) * gammaKernel x h y) volume := by
      simpa only [pow_one] using integrable_sub_pow_mul_gammaKernel hx hh x 1
    have hi2 := integrable_sub_pow_mul_gammaKernel hx hh x 2
    have h_eq : (fun y ↦ (g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) *
        gammaKernel x h y) =
        fun y ↦ (g y * gammaKernel x h y - g x * gammaKernel x h y) -
          (g1 * ((y - x) * gammaKernel x h y) +
          (g2 / 2) * ((y - x) ^ 2 * gammaKernel x h y)) := funext fun y ↦ by ring
    rw [h_eq]
    have hstep1 := integral_sub (hi_g.sub (hi0.const_mul (g x)))
      ((hi1.const_mul g1).add (hi2.const_mul (g2 / 2)))
    have hstep2 := integral_sub hi_g (hi0.const_mul (g x))
    have hstep3 := integral_add (hi1.const_mul g1) (hi2.const_mul (g2 / 2))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hstep1 hstep2 hstep3
    rw [hstep1, hstep2, hstep3,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_gammaKernel_eq_one hx hh, integral_sub_mul_gammaKernel hx hh,
      integral_sub_sq_mul_gammaKernel hx hh]; ring
  have hlim_rem : Tendsto (fun h ↦
      (∫ y, (g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) * gammaKernel x h y) / h)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont2 : ContinuousAt (iteratedDeriv 2 (c2ExtensionIci g)) x :=
      (hG.continuous_iteratedDeriv 2 le_rfl).continuousAt
    set η : ℝ := ε / (2 * (x + 3))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hcont2 η hη
    have hR_loc : ∀ y, 0 ≤ y → |y - x| < δ →
        |g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)| ≤ η / 2 * (y - x) ^ 2 := by
      intro y hy hlt
      rcases eq_or_ne x y with rfl | hne
      · simp
      obtain ⟨z, hz, hlag⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (f := c2ExtensionIci g) (n := 1) hne
          hG.contDiffOn
      rw [TauCeti.taylorWithinEval_uIcc_eq_univ hne (hG.contDiffAt.of_le (by norm_num)),
        taylorWithinEval_one_c2ExtensionIci hg_c2 hx, c2ExtensionIci_eq_of_nonneg g hy,
        show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] at hlag
      have hzx : dist z x < δ := by
        rw [Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc (uIoo_subset_uIcc_self hz)).trans_lt hlt
      have hd2 : |iteratedDeriv 2 (c2ExtensionIci g) z - g2| < η := by
        dsimp only [g2]
        rw [← iteratedDeriv_two_c2ExtensionIci_of_nonneg hg_c2 hx]
        simpa only [Real.dist_eq] using hδ_cont hzx
      have heq : g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2) =
          (iteratedDeriv 2 (c2ExtensionIci g) z - g2) / 2 * (y - x) ^ 2 := by linarith
      rw [heq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd2.le (by norm_num))
        (sq_nonneg _)
    have h4_lim : Tendsto (fun h : ℝ ↦
        (M₂ / δ ^ 2) * ((3 * x ^ 2 + 26 * x * h + 24 * h ^ 2) * h)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun h : ℝ ↦
          (M₂ / δ ^ 2) * ((3 * x ^ 2 + 26 * x * h + 24 * h ^ 2) * h) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos),
      h4_lim.eventually (gt_mem_nhds (half_pos hε))] with h hh hh1 hsmall
    have hh0 : 0 < h := hh
    have hi_g : Integrable (fun y ↦ g y * gammaKernel x h y) volume :=
      integrable_mul_gammaScalePDFReal_of_bounded (a := x / h + 1) (b := h)
        (by positivity) hh0 hg_meas hM₀
    have hi0 := integrable_gammaKernel hx hh0
    have hi1 : Integrable (fun y ↦ (y - x) * gammaKernel x h y) volume := by
      simpa only [pow_one] using integrable_sub_pow_mul_gammaKernel hx hh0 x 1
    have hi2 := integrable_sub_pow_mul_gammaKernel hx hh0 x 2
    have hi4 := integrable_sub_pow_mul_gammaKernel hx hh0 x 4
    have hi_rem : Integrable
        (fun y ↦ (g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) * gammaKernel x h y)
        volume := by
      have h_eq : (fun y ↦ (g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) *
          gammaKernel x h y) = fun y ↦ (g y * gammaKernel x h y - g x * gammaKernel x h y) -
            (g1 * ((y - x) * gammaKernel x h y) + (g2 / 2) * ((y - x) ^ 2 * gammaKernel x h y)) :=
        funext fun y ↦ by ring
      exact h_eq ▸ (hi_g.sub (hi0.const_mul (g x))).sub
        ((hi1.const_mul g1).add (hi2.const_mul (g2 / 2)))
    have hpt : ∀ y : ℝ,
        ‖(g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) * gammaKernel x h y‖ ≤
          (η / 2) * ((y - x) ^ 2 * gammaKernel x h y) +
            (M₂ / δ ^ 2) * ((y - x) ^ 4 * gammaKernel x h y) := fun y ↦ by
      rcases le_or_gt y 0 with hy | hy
      · rw [gammaKernel_of_nonpos hy]; simp
      · have hk_nn : 0 ≤ gammaKernel x h y := gammaKernel_nonneg x h y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
        by_cases hlt : |y - x| < δ
        · have h1 := mul_le_mul_of_nonneg_right (hR_loc y hy.le hlt) hk_nn
          have h2 : 0 ≤ (M₂ / δ ^ 2) * ((y - x) ^ 4 * gammaKernel x h y) := by positivity
          linarith
        · have hsq : 1 ≤ (y - x) ^ 2 / δ ^ 2 := by
            rw [one_le_div (sq_pos_of_pos hδ), ← sq_abs (y - x)]
            exact pow_le_pow_left₀ hδ.le (not_lt.mp hlt) 2
          have h1 : 0 ≤ (η / 2) * ((y - x) ^ 2 * gammaKernel x h y) := by positivity
          have h2 : |g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)| * gammaKernel x h y ≤
              (M₂ / δ ^ 2) * ((y - x) ^ 4 * gammaKernel x h y) := by
            calc _ ≤ (M₂ * (y - x) ^ 2) * gammaKernel x h y :=
                    mul_le_mul_of_nonneg_right (hR_bdd y hy.le) hk_nn
              _ ≤ (M₂ * (y - x) ^ 2) * ((y - x) ^ 2 / δ ^ 2) * gammaKernel x h y := by
                    nlinarith [mul_le_mul_of_nonneg_left hsq
                      (show 0 ≤ M₂ * (y - x) ^ 2 by positivity)]
              _ = _ := by ring
          linarith
    have hnorm : |∫ y, (g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) *
        gammaKernel x h y| ≤ (η / 2) * ((x + 2 * h) * h) +
          (M₂ / δ ^ 2) * ((3 * x ^ 2 + 26 * x * h + 24 * h ^ 2) * h ^ 2) := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ∫ y, ‖(g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) * gammaKernel x h y‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ y, ((η / 2) * ((y - x) ^ 2 * gammaKernel x h y) +
              (M₂ / δ ^ 2) * ((y - x) ^ 4 * gammaKernel x h y)) :=
              integral_mono hi_rem.norm
                ((hi2.const_mul (η / 2)).add (hi4.const_mul (M₂ / δ ^ 2))) hpt
        _ = _ := by
              rw [integral_add (hi2.const_mul (η / 2)) (hi4.const_mul (M₂ / δ ^ 2)),
                integral_const_mul, integral_const_mul, integral_sub_sq_mul_gammaKernel hx hh0,
                integral_sub_pow_four_mul_gammaKernel hx hh0]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hh0]
    have hdiv : |∫ y, (g y - (g x + g1 * (y - x) + g2 / 2 * (y - x) ^ 2)) *
        gammaKernel x h y| / h ≤ (η / 2) * (x + 2 * h) +
          (M₂ / δ ^ 2) * ((3 * x ^ 2 + 26 * x * h + 24 * h ^ 2) * h) := by
      rw [div_le_iff₀ hh0]; linarith
    have hfirst : (η / 2) * (x + 2 * h) < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_left (show x + 2 * h < x + 3 by linarith [Set.mem_Iio.mp hh1])
        (half_pos hη)
      have h2 : (η / 2) * (x + 3) = ε / 4 := by
        dsimp only [η]; field_simp [show (x + 3 : ℝ) ≠ 0 by positivity]; ring
      linarith
    linarith
  have hmain_lim : Tendsto (fun h : ℝ ↦ g1 + g2 / 2 * (x + 2 * h)) (𝓝[>] 0)
      (𝓝 (g1 + x / 2 * g2)) := by
    have hc : Continuous fun h : ℝ ↦ g1 + g2 / 2 * (x + 2 * h) := by fun_prop
    simpa only [mul_zero, add_zero, show g1 + g2 / 2 * x = g1 + x / 2 * g2 by ring] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := hmain_lim.add hlim_rem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  rw [h_decomp hh0]; field_simp [hh0.ne']; ring

/-- Sequential second-order bias expansion for Chen's Gamma kernel along any positive bandwidth
family $h_n \to 0^+$. -/
theorem tendsto_div_integral_mul_gammaKernel_sub_of_tendsto {ι : Type*} {l : Filter ι}
    {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) {g : ℝ → ℝ} {M₀ M₂ x : ℝ}
    (hx : 0 ≤ x) (hg_meas : Measurable g) (hg_c2 : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hM₀ : ∀ y, 0 ≤ y → |g y| ≤ M₀)
    (hM₂ : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 g (Set.Ici 0) y| ≤ M₂) :
    Tendsto (fun n ↦ ((∫ y, g y * gammaKernel x (h n) y) - g x) / h n) l
      (𝓝 (derivWithin g (Set.Ici 0) x + x / 2 * iteratedDerivWithin 2 g (Set.Ici 0) x)) :=
  (tendsto_div_integral_mul_gammaKernel_sub hx hg_meas hg_c2 hM₀ hM₂).comp hh

/-- Product rule for `iteratedDerivWithin 2` on $[0, \infty)$ for two $C^2([0, \infty))$ functions.
-/
private lemma iteratedDerivWithin_two_mul_Ici {R f : ℝ → ℝ}
    (hR : ContDiffOn ℝ 2 R (Set.Ici 0)) (hf : ContDiffOn ℝ 2 f (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin 2 (fun y ↦ R y * f y) (Set.Ici 0) x =
      iteratedDerivWithin 2 R (Set.Ici 0) x * f x +
        2 * derivWithin R (Set.Ici 0) x * derivWithin f (Set.Ici 0) x +
        R x * iteratedDerivWithin 2 f (Set.Ici 0) x := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have h1 : ∀ y ∈ Set.Ici (0 : ℝ),
      derivWithin (fun t ↦ R t * f t) (Set.Ici 0) y =
        derivWithin R (Set.Ici 0) y * f y + R y * derivWithin f (Set.Ici 0) y := fun y hy ↦
    ((hR.differentiableOn (by norm_num) y hy).hasDerivWithinAt.mul
      (hf.differentiableOn (by norm_num) y hy).hasDerivWithinAt).derivWithin (hu y hy)
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr h1 (h1 x hx)]
  have hR' : ContDiffOn ℝ 1 (derivWithin R (Set.Ici 0)) (Set.Ici 0) :=
    hR.derivWithin hu (by norm_num)
  have hf' : ContDiffOn ℝ 1 (derivWithin f (Set.Ici 0)) (Set.Ici 0) :=
    hf.derivWithin hu (by norm_num)
  have hAB : HasDerivWithinAt (fun t ↦ derivWithin R (Set.Ici 0) t * f t +
      R t * derivWithin f (Set.Ici 0) t)
      (derivWithin (derivWithin R (Set.Ici 0)) (Set.Ici 0) x * f x +
        derivWithin R (Set.Ici 0) x * derivWithin f (Set.Ici 0) x +
        (derivWithin R (Set.Ici 0) x * derivWithin f (Set.Ici 0) x +
          R x * derivWithin (derivWithin f (Set.Ici 0)) (Set.Ici 0) x)) (Set.Ici 0) x :=
    ((hR'.differentiableOn (by norm_num) x hx).hasDerivWithinAt.mul
      (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt).add
      ((hR.differentiableOn (by norm_num) x hx).hasDerivWithinAt.mul
        (hf'.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
  rw [hAB.derivWithin (hu x hx), ← iteratedDerivWithin_one (f := R), ← iteratedDerivWithin_succ,
    ← iteratedDerivWithin_one (f := f), ← iteratedDerivWithin_succ]; ring

/-- **Weighted-product second-order bias expansion**: for Borel measurable $C^2([0, \infty))$
functions $R, f$ whose values and second derivatives are bounded on $[0, \infty)$,
$h^{-1}\bigl(\int R(y) f(y) K(x, h, y)\,\mathrm{d}y - R(x)\int f(y) K(x, h, y)\,\mathrm{d}y\bigr)
\to R'(x) f(x) + \frac{x}{2} R''(x) f(x) + x R'(x) f'(x)$ as $h \to 0^+$ for every $x \ge 0$. -/
theorem tendsto_div_integral_mul_sub_mul_gammaKernel {R f : ℝ → ℝ} {MR₀ MR₂ Mf₀ Mf₂ x : ℝ}
    (hx : 0 ≤ x) (hR_meas : Measurable R) (hf_meas : Measurable f)
    (hR_c2 : ContDiffOn ℝ 2 R (Set.Ici 0)) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ici 0))
    (hMR₀ : ∀ y, 0 ≤ y → |R y| ≤ MR₀)
    (hMR₂ : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 R (Set.Ici 0) y| ≤ MR₂)
    (hMf₀ : ∀ y, 0 ≤ y → |f y| ≤ Mf₀)
    (hMf₂ : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 f (Set.Ici 0) y| ≤ Mf₂) :
    Tendsto (fun h ↦
      ((∫ y, R y * f y * gammaKernel x h y) - R x * ∫ y, f y * gammaKernel x h y) / h)
      (𝓝[>] 0)
      (𝓝 (derivWithin R (Set.Ici 0) x * f x +
        x / 2 * iteratedDerivWithin 2 R (Set.Ici 0) x * f x +
        x * derivWithin R (Set.Ici 0) x * derivWithin f (Set.Ici 0) x)) := by
  have hMR₀_nn : 0 ≤ MR₀ := (abs_nonneg _).trans (hMR₀ 0 le_rfl)
  have hMf₀_nn : 0 ≤ Mf₀ := (abs_nonneg _).trans (hMf₀ 0 le_rfl)
  have hMR₂_nn : 0 ≤ MR₂ := (abs_nonneg _).trans (hMR₂ 0 le_rfl)
  have hMf₂_nn : 0 ≤ Mf₂ := (abs_nonneg _).trans (hMf₂ 0 le_rfl)
  have hRf_bdd0 : ∀ y, 0 ≤ y → |R y * f y| ≤ MR₀ * Mf₀ := fun y hy ↦ by
    rw [abs_mul]; exact mul_le_mul (hMR₀ y hy) (hMf₀ y hy) (abs_nonneg _) hMR₀_nn
  have hRf_bdd2 : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 (fun t ↦ R t * f t) (Set.Ici 0) y| ≤
      MR₂ * Mf₀ + 2 * (2 * MR₀ + MR₂ / 2) * (2 * Mf₀ + Mf₂ / 2) + MR₀ * Mf₂ := fun y hy ↦ by
    rw [iteratedDerivWithin_two_mul_Ici hR_c2 hf_c2 hy]
    have h1 := abs_derivWithin_Ici_le_of_bounded hR_c2 hMR₀ hMR₂ hy
    have h2 := abs_derivWithin_Ici_le_of_bounded hf_c2 hMf₀ hMf₂ hy
    have ha : |iteratedDerivWithin 2 R (Set.Ici 0) y * f y| ≤ MR₂ * Mf₀ := by
      rw [abs_mul]; exact mul_le_mul (hMR₂ y hy) (hMf₀ y hy) (abs_nonneg _) hMR₂_nn
    have hb : |2 * derivWithin R (Set.Ici 0) y * derivWithin f (Set.Ici 0) y| ≤
        2 * (2 * MR₀ + MR₂ / 2) * (2 * Mf₀ + Mf₂ / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
    have hc : |R y * iteratedDerivWithin 2 f (Set.Ici 0) y| ≤ MR₀ * Mf₂ := by
      rw [abs_mul]; exact mul_le_mul (hMR₀ y hy) (hMf₂ y hy) (abs_nonneg _) hMR₀_nn
    linarith [abs_add_le
      (iteratedDerivWithin 2 R (Set.Ici 0) y * f y +
        2 * derivWithin R (Set.Ici 0) y * derivWithin f (Set.Ici 0) y)
      (R y * iteratedDerivWithin 2 f (Set.Ici 0) y),
      abs_add_le (iteratedDerivWithin 2 R (Set.Ici 0) y * f y)
        (2 * derivWithin R (Set.Ici 0) y * derivWithin f (Set.Ici 0) y)]
  have hlim_Rf := tendsto_div_integral_mul_gammaKernel_sub (g := fun y ↦ R y * f y) hx
    (hR_meas.mul hf_meas) (hR_c2.mul hf_c2) hRf_bdd0 hRf_bdd2
  have hlim_f := tendsto_div_integral_mul_gammaKernel_sub hx hf_meas hf_c2 hMf₀ hMf₂
  have hsub := hlim_Rf.sub (hlim_f.const_mul (R x))
  have hd1 : derivWithin (fun y ↦ R y * f y) (Set.Ici 0) x =
      derivWithin R (Set.Ici 0) x * f x + R x * derivWithin f (Set.Ici 0) x :=
    ((hR_c2.differentiableOn (by norm_num) x hx).hasDerivWithinAt.mul
      (hf_c2.differentiableOn (by norm_num) x hx).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 x hx)
  have htarget :
      derivWithin (fun y ↦ R y * f y) (Set.Ici 0) x +
        x / 2 * iteratedDerivWithin 2 (fun y ↦ R y * f y) (Set.Ici 0) x -
        R x * (derivWithin f (Set.Ici 0) x + x / 2 * iteratedDerivWithin 2 f (Set.Ici 0) x) =
      derivWithin R (Set.Ici 0) x * f x +
        x / 2 * iteratedDerivWithin 2 R (Set.Ici 0) x * f x +
        x * derivWithin R (Set.Ici 0) x * derivWithin f (Set.Ici 0) x := by
    rw [hd1, iteratedDerivWithin_two_mul_Ici hR_c2 hf_c2 hx]; ring
  rw [htarget] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  ring

/-- Sequential weighted-product second-order bias expansion along any positive bandwidth family
$h_n \to 0^+$. -/
theorem tendsto_div_integral_mul_sub_mul_gammaKernel_of_tendsto {ι : Type*} {l : Filter ι}
    {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) {R f : ℝ → ℝ}
    {MR₀ MR₂ Mf₀ Mf₂ x : ℝ} (hx : 0 ≤ x) (hR_meas : Measurable R) (hf_meas : Measurable f)
    (hR_c2 : ContDiffOn ℝ 2 R (Set.Ici 0)) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ici 0))
    (hMR₀ : ∀ y, 0 ≤ y → |R y| ≤ MR₀)
    (hMR₂ : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 R (Set.Ici 0) y| ≤ MR₂)
    (hMf₀ : ∀ y, 0 ≤ y → |f y| ≤ Mf₀)
    (hMf₂ : ∀ y, 0 ≤ y → |iteratedDerivWithin 2 f (Set.Ici 0) y| ≤ Mf₂) :
    Tendsto (fun n ↦
      ((∫ y, R y * f y * gammaKernel x (h n) y) - R x * ∫ y, f y * gammaKernel x (h n) y) / h n)
      l
      (𝓝 (derivWithin R (Set.Ici 0) x * f x +
        x / 2 * iteratedDerivWithin 2 R (Set.Ici 0) x * f x +
        x * derivWithin R (Set.Ici 0) x * derivWithin f (Set.Ici 0) x)) :=
  (tendsto_div_integral_mul_sub_mul_gammaKernel hx hR_meas hf_meas hR_c2 hf_c2
    hMR₀ hMR₂ hMf₀ hMf₂).comp hh

/-! ### Design-point derivative and Lipschitz continuity of Chen's Gamma kernel -/

/-- Exact design-point derivative of Chen's Gamma kernel via `Real.digamma`: for $x > 0, h > 0,
y > 0$,
$\partial_x K(x, h, y) = h^{-1} K(x, h, y) \bigl(\log(y / h) - \psi(x / h + 1)\bigr)$. -/
theorem hasDerivAt_gammaKernel_left {x h y : ℝ} (hx : 0 < x) (hh : 0 < h) (hy : 0 < y) :
    HasDerivAt (fun t ↦ gammaKernel t h y)
      (h⁻¹ * gammaKernel x h y * (Real.log (y / h) - Real.digamma (x / h + 1))) x := by
  have ha : 0 < x / h + 1 := by positivity
  have hreg : ∀ m : ℕ, x / h + 1 ≠ -(m : ℝ) := fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog_eq : ∀ᶠ t in 𝓝 x, gammaKernel t h y = Real.exp (t / h * Real.log (y / h) -
      y / h - Real.log h - Real.log (Real.Gamma (t / h + 1))) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hat : 0 < t / h + 1 := by positivity
    rw [← Real.exp_log (gammaKernel_pos ht0.le hh hy)]
    congr 1
    rw [gammaKernel_eq_formula ht0.le hh hy, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.Gamma_pos_of_pos hat).ne',
      Real.log_rpow hy, Real.log_rpow hh, Real.log_exp, Real.log_div hy.ne' hh.ne']; ring
  have hd_lin : HasDerivAt (fun t : ℝ ↦ t / h) h⁻¹ x := by
    simpa only [id_eq, one_div] using (hasDerivAt_id x).div_const h
  have hd_arg : HasDerivAt (fun t : ℝ ↦ t / h + 1) h⁻¹ x := hd_lin.add_const 1
  have hd_logG : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t / h + 1)))
      (Real.digamma (x / h + 1) * h⁻¹) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log_Gamma hreg).comp x hd_arg
  have hd_exp : HasDerivAt
      (fun t ↦ t / h * Real.log (y / h) - y / h - Real.log h -
        Real.log (Real.Gamma (t / h + 1)))
      (h⁻¹ * Real.log (y / h) - Real.digamma (x / h + 1) * h⁻¹) x :=
    (((hd_lin.mul_const (Real.log (y / h))).sub_const (y / h)).sub_const (Real.log h)).sub hd_logG
  have hd := hd_exp.exp
  rw [(hlog_eq.self_of_nhds).symm] at hd
  exact (hd.congr_of_eventuallyEq hlog_eq).congr_deriv (by ring)

/-- Elementary bound $|\log u| \exp(M(1 - u + \log u)) \le 2 e$ for all $u > 0$ and $M \ge 1$. -/
private lemma abs_log_mul_exp_sub_add_log_le {M u : ℝ} (hM : 1 ≤ M) (hu : 0 < u) :
    |Real.log u| * Real.exp (M * (1 - u + Real.log u)) ≤ 2 * Real.exp 1 := by
  have hconc : 1 - u + Real.log u ≤ 0 := by linarith [Real.log_le_sub_one_of_pos hu]
  have hexp_le : Real.exp (M * (1 - u + Real.log u)) ≤ Real.exp (1 - u + Real.log u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp1 : Real.exp (1 - u + Real.log u) = Real.exp 1 * (u * Real.exp (-u)) := by
    rw [show 1 - u + Real.log u = 1 + (-u) + Real.log u by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hu]; ring
  have h1 : |Real.log u| * (u * Real.exp (-u)) ≤ 2 := by
    rcases le_or_gt 1 u with hge | hlt
    · rw [abs_of_nonneg (Real.log_nonneg hge)]
      have hsq : u ^ 2 ≤ 2 * Real.exp u := by
        have h2 := Real.sum_le_exp_of_nonneg hu.le 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
          Nat.cast_one, Nat.cast_ofNat, div_one] at h2
        linarith
      have hprod : u * u * Real.exp (-u) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u), ← sq]; exact hsq
      calc Real.log u * (u * Real.exp (-u))
          ≤ u * (u * Real.exp (-u)) :=
              mul_le_mul_of_nonneg_right
                ((Real.log_le_sub_one_of_pos hu).trans (by linarith)) (by positivity)
        _ = u * u * Real.exp (-u) := by ring
        _ ≤ 2 := hprod
    · rw [abs_of_neg (Real.log_neg hu hlt)]
      have hinv := (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)).trans (by linarith : u⁻¹ - 1 ≤ u⁻¹)
      calc -Real.log u * (u * Real.exp (-u))
          = Real.log u⁻¹ * u * Real.exp (-u) := by rw [← Real.log_inv]; ring
        _ ≤ u⁻¹ * u * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hinv hu.le)
              (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ = 1 := by rw [inv_mul_cancel₀ hu.ne', one_mul]
        _ ≤ 2 := by norm_num
  calc |Real.log u| * Real.exp (M * (1 - u + Real.log u))
      ≤ |Real.log u| * Real.exp (1 - u + Real.log u) :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    _ = Real.exp 1 * (|Real.log u| * (u * Real.exp (-u))) := by rw [hexp1]; ring
    _ ≤ Real.exp 1 * 2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    _ = 2 * Real.exp 1 := by ring

/-- **Design-point Lipschitz bound for Chen's Gamma kernel**: for any $a > 0$, $b \in \mathbb{R}$,
and $h_0 > 0$, there exist $C > 0$ and $h_1 \in (0, h_0]$ such that
$|K(x, h, y) - K(u, h, y)| \le C |x - u| / \sqrt{h^3}$ for all $h \in (0, h_1]$, $y > 0$, and
$x, u \in [a, b]$. -/
theorem exists_pos_abs_gammaKernel_sub_le {a b h₀ : ℝ} (ha : 0 < a) (hh₀ : 0 < h₀) :
    ∃ C > 0, ∃ h₁ > 0, h₁ ≤ h₀ ∧
      ∀ {h y x u : ℝ}, 0 < h → h ≤ h₁ → 0 < y → x ∈ Set.Icc a b →
        u ∈ Set.Icc a b →
        |gammaKernel x h y - gammaKernel u h y| ≤ C * |x - u| / Real.sqrt (h ^ 3) := by
  set h₁ : ℝ := min h₀ a
  set C : ℝ := Real.exp 2 / Real.sqrt (2 * Real.pi * a) * (2 * Real.exp 1 + 2)
  refine ⟨C, by positivity, h₁, lt_min hh₀ ha, min_le_left h₀ a, ?_⟩
  intro h y x u hh hhh₁ hy hx hu
  have hha : h ≤ a := hhh₁.trans (min_le_right h₀ a)
  have hderiv_bd : ∀ t ∈ Set.Icc a b,
      ‖h⁻¹ * gammaKernel t h y * (Real.log (y / h) - Real.digamma (t / h + 1))‖ ≤
        C / Real.sqrt (h ^ 3) := fun t ht ↦ by
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hM : 1 ≤ t / h := (one_le_div hh).mpr (hha.trans ht.1)
    have hth_pos : 0 < t / h := div_pos ht_pos hh
    have hdig : |Real.log (t / h) - Real.digamma (t / h + 1)| ≤ 2 * (h / t) := by
      have hreg : ∀ m : ℕ, t / h ≠ -(m : ℝ) := fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Real.digamma_apply_add_one hreg,
        show Real.log (t / h) - (Real.digamma (t / h) + 1 / (t / h)) =
          -(Real.digamma (t / h) - Real.log (t / h)) - 1 / (t / h) by ring]
      have h1 := Real.abs_digamma_sub_log_le hth_pos
      have h2 : |-(Real.digamma (t / h) - Real.log (t / h)) - 1 / (t / h)| ≤
          |Real.digamma (t / h) - Real.log (t / h)| + 1 / (t / h) := by
        simpa only [abs_neg, abs_of_pos (one_div_pos.mpr hth_pos)] using
          abs_sub (-(Real.digamma (t / h) - Real.log (t / h))) (1 / (t / h))
      rw [one_div_div] at h2 h1 ⊢; linarith
    have hlog_split : Real.log (y / h) - Real.digamma (t / h + 1) =
        Real.log (y / t) + (Real.log (t / h) - Real.digamma (t / h + 1)) := by
      rw [Real.log_div hy.ne' hh.ne', Real.log_div hy.ne' ht_pos.ne',
        Real.log_div ht_pos.ne' hh.ne']; ring
    have hK_mode : gammaKernel t h t ≤ Real.exp 2 / Real.sqrt (2 * Real.pi * a * h) := by
      rw [gammaKernel_self_eq_stirlingRatio_div_sqrt ht_pos hh]
      have hS : stirlingRatio (t / h) ≤ Real.exp 2 :=
        (exp_neg_two_div_le_stirlingRatio_le hth_pos).2.trans
          (Real.exp_le_exp.mpr (by rw [div_le_iff₀ hth_pos]; linarith))
      have hsq : Real.sqrt (2 * Real.pi * a * h) ≤ Real.sqrt (2 * Real.pi * t * h) := by
        have hat := ht.1; gcongr
      exact div_le_div₀ (by positivity) hS (Real.sqrt_pos.mpr (by positivity)) hsq
    have hexp_le1 : Real.exp (t / h * (1 - y / t + Real.log (y / t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hth_pos.le
        (by linarith [Real.log_le_sub_one_of_pos (div_pos hy ht_pos)]))
    have hterm1 := abs_log_mul_exp_sub_add_log_le hM (div_pos hy ht_pos)
    have hterm2 : |Real.log (t / h) - Real.digamma (t / h + 1)| *
        Real.exp (t / h * (1 - y / t + Real.log (y / t))) ≤ 2 := by
      have hht : h / t ≤ 1 := (div_le_one ht_pos).mpr (hha.trans ht.1)
      exact (mul_le_mul (by linarith) hexp_le1 (Real.exp_pos _).le (by norm_num)).trans_eq
        (mul_one _)
    have hcomb : |Real.log (y / h) - Real.digamma (t / h + 1)| *
        Real.exp (t / h * (1 - y / t + Real.log (y / t))) ≤ 2 * Real.exp 1 + 2 := by
      rw [hlog_split]
      have hmul := mul_le_mul_of_nonneg_right
        (abs_add_le (Real.log (y / t)) (Real.log (t / h) - Real.digamma (t / h + 1)))
        (Real.exp_pos (t / h * (1 - y / t + Real.log (y / t)))).le
      linarith
    have hsqrt_h3 : Real.sqrt (2 * Real.pi * a * h) * h =
        Real.sqrt (2 * Real.pi * a) * Real.sqrt (h ^ 3) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; ring
    rw [gammaKernel_eq_self_mul_exp ht_pos hh hy, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hh), abs_of_pos (gammaKernel_pos ht_pos.le hh ht_pos),
      abs_of_pos (Real.exp_pos _)]
    calc h⁻¹ * (gammaKernel t h t * Real.exp (t / h * (1 - y / t + Real.log (y / t)))) *
          |Real.log (y / h) - Real.digamma (t / h + 1)|
        = h⁻¹ * gammaKernel t h t * (|Real.log (y / h) - Real.digamma (t / h + 1)| *
            Real.exp (t / h * (1 - y / t + Real.log (y / t)))) := by ring
      _ ≤ h⁻¹ * (Real.exp 2 / Real.sqrt (2 * Real.pi * a * h)) * (2 * Real.exp 1 + 2) := by
            gcongr
      _ = C / Real.sqrt (h ^ 3) := by
            dsimp only [C]; rw [inv_mul_eq_div, div_div, hsqrt_h3]
            have hne1 : Real.sqrt (2 * Real.pi * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hne2 : Real.sqrt (h ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hh 3)).ne'
            field_simp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc a b) (f := fun t ↦ gammaKernel t h y) (C := C / Real.sqrt (h ^ 3))
    (fun t ht ↦ (hasDerivAt_gammaKernel_left (ha.trans_le ht.1) hh hy).hasDerivWithinAt)
    hderiv_bd (convex_Icc a b) hu hx
  simpa only [Real.norm_eq_abs, div_mul_eq_mul_div] using hmv

end ProbabilityTheory

end
